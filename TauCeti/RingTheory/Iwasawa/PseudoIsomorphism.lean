/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Iwasawa.PseudoNull.Basic
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.Algebra.Module.Torsion.Basic

public import Mathlib.RingTheory.QuotSMulTop

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.NumberTheory.Padics.PowerSeries.Ideal
import TauCeti.RingTheory.Finiteness.Finsupp
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.Support.Basic

/-!
# Pseudo-isomorphisms

A linear map `f : M → N` of modules over a commutative ring `A` is a *pseudo-isomorphism* if its
kernel and cokernel are pseudo-null. The structure theory of finitely generated modules over a
noetherian normal domain, and in particular of Iwasawa modules over `Λ = O⟦T⟧`, classifies modules
up to pseudo-isomorphism: a finitely generated `Λ`-module admits a pseudo-isomorphism to an
elementary module, and the characteristic ideal and the invariants `μ` and `λ` are invariant under
pseudo-isomorphism.

Over a noetherian ring a map of finitely generated modules is a pseudo-isomorphism exactly when it
becomes an isomorphism after localizing at every prime of height at most one. This local
criterion drives the rest of the file: pseudo-isomorphisms compose, multiplication by an element
lying in no prime of height at most one of the support is a pseudo-isomorphism, and a
pseudo-isomorphism onto a finitely generated torsion module can be reversed. The last statement
fails for modules that are not torsion: over `ℤ_p⟦T⟧` the inclusion of the maximal ideal is a
pseudo-isomorphism, while no pseudo-isomorphism goes the other way (Neukirch–Schmidt–Wingberg,
Chapter V, §3, Exercise 1).

## Main definitions

* `TauCeti.Iwasawa.IsPseudoIsomorphism f`: the kernel and the cokernel of `f` are pseudo-null.

## Main results

* `TauCeti.Iwasawa.isPseudoIsomorphism_iff_bijective_localizedModule_map`: the local criterion,
  over a noetherian ring and for finitely generated modules.
* `TauCeti.Iwasawa.IsPseudoIsomorphism.comp`: over a noetherian ring, composites of
  pseudo-isomorphisms are pseudo-isomorphisms.
* `TauCeti.Iwasawa.IsPseudoIsomorphism.prodMap`: a product of pseudo-isomorphisms is a
  pseudo-isomorphism.
* `TauCeti.Iwasawa.IsPseudoIsomorphism.restrictScalars`: restriction of scalars along a finite
  algebra preserves pseudo-isomorphisms.
* `TauCeti.Iwasawa.IsPseudoIsomorphism.restrict_torsion`: over a noetherian domain, a
  pseudo-isomorphism restricts to a pseudo-isomorphism between the torsion submodules.
* `TauCeti.Iwasawa.IsPseudoIsomorphism.isTorsion_iff`: over a domain, the source of a
  pseudo-isomorphism is torsion iff its target is.
* `TauCeti.Iwasawa.IsPseudoIsomorphism.finite_iff`: over a noetherian ring, the source of a
  pseudo-isomorphism is finitely generated iff its target is.
* `TauCeti.Iwasawa.isPseudoIsomorphism_lsmul`: multiplication by `a` on a finitely generated
  module `M` is a pseudo-isomorphism if `a` lies in no prime of height at most one in the support
  of `M`.
* `TauCeti.Iwasawa.isPseudoIsomorphism_prod_mkQ`: if `φ : M → N` restricts to multiplication by
  `a` on a finitely generated submodule `N`, and `a` lies in no prime of height at most one in the
  support of `N`, then `φ.prod N.mkQ : M → N × M ⧸ N` is a pseudo-isomorphism.
* `TauCeti.Iwasawa.IsPseudoIsomorphism.exists_reverse`: over a noetherian ring, a
  pseudo-isomorphism `M → N` onto a finitely generated torsion module gives a pseudo-isomorphism
  `N → M`.
* `TauCeti.Iwasawa.isPseudoIsomorphism_iff_bijective`: over a ring of dimension at most one, such
  as a Dedekind domain, pseudo-isomorphisms are the isomorphisms.
* `TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite`: over a noetherian local ring of dimension two
  with finite residue field, such as `O⟦T⟧`, a pseudo-isomorphism is a map with finite kernel and
  cokernel.
* `TauCeti.Iwasawa.IsPseudoIsomorphism.natCard_quotSMulTop_div_natCard_torsionBy_eq`: over such a
  ring, a pseudo-isomorphism `M → N` preserves the Euler quotient `#(M ⧸ rM) / #M[r]` of every
  scalar `r`; `TauCeti.Iwasawa.IsPseudoIsomorphism.finite_torsionBy_iff` and
  `TauCeti.Iwasawa.IsPseudoIsomorphism.finite_quotSMulTop_iff` say that it preserves the finiteness
  of `M[r]` and of `M ⧸ rM`.

The examples at the end of the file are over `Λ = ℤ_p⟦T⟧`. The first checks the multiplication
criterion: multiplication by `p` on `Λ ⧸ (T) ≅ ℤ_p` is a pseudo-isomorphism, although it is not
surjective. The second shows that the relation is not symmetric on modules that are not torsion:
the inclusion of the maximal ideal `𝔪` is a pseudo-isomorphism, but no map `Λ → 𝔪` is one.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, (5.1.5)–(5.1.7).
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §13.1.
-/

public section

namespace TauCeti.Iwasawa

variable {A : Type*} [CommRing A] {M N P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N]
  [Module A N] [AddCommGroup P] [Module A P]

/-- A linear map `f : M → N` is a *pseudo-isomorphism* if its kernel and its cokernel
`N ⧸ range f` are pseudo-null. -/
structure IsPseudoIsomorphism (f : M →ₗ[A] N) : Prop where
  /-- The kernel of a pseudo-isomorphism is pseudo-null. -/
  isPseudoNull_ker : IsPseudoNull A (LinearMap.ker f)
  /-- The cokernel of a pseudo-isomorphism is pseudo-null. -/
  isPseudoNull_coker : IsPseudoNull A (N ⧸ LinearMap.range f)

namespace IsPseudoIsomorphism

/-- A bijective linear map is a pseudo-isomorphism. -/
theorem of_bijective {f : M →ₗ[A] N} (hf : Function.Bijective f) : IsPseudoIsomorphism f where
  isPseudoNull_ker := by
    have := Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hf.1)
    exact .of_subsingleton
  isPseudoNull_coker := by
    have := Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hf.2)
    exact .of_subsingleton

/-- A pseudo-isomorphism becomes bijective after localizing at a prime of height at most one. -/
theorem bijective_localizedModule_map {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f)
    (𝔭 : PrimeSpectrum A) (h𝔭 : 𝔭.asIdeal.height ≤ 1) :
    Function.Bijective (LocalizedModule.map 𝔭.asIdeal.primeCompl f) :=
  ⟨(LinearMap.localizedMap_injective_iff_subsingleton_localized_ker _ f).mpr
      (hf.isPseudoNull_ker.subsingleton_localizedModule 𝔭 h𝔭),
    (LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker _ f).mpr
      (hf.isPseudoNull_coker.subsingleton_localizedModule 𝔭 h𝔭)⟩

/-- Over a noetherian ring, a map of finitely generated modules that becomes bijective after
localizing at every prime of height at most one is a pseudo-isomorphism. -/
theorem of_bijective_localizedModule_map [IsNoetherianRing A] [Module.Finite A M]
    [Module.Finite A N] {f : M →ₗ[A] N}
    (h : ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height ≤ 1 →
      Function.Bijective (LocalizedModule.map 𝔭.asIdeal.primeCompl f)) :
    IsPseudoIsomorphism f where
  isPseudoNull_ker := ⟨inferInstance, fun 𝔭 h𝔭 ↦
    (LinearMap.localizedMap_injective_iff_subsingleton_localized_ker _ f).mp (h 𝔭 h𝔭).1⟩
  isPseudoNull_coker := ⟨inferInstance, fun 𝔭 h𝔭 ↦
    (LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker _ f).mp (h 𝔭 h𝔭).2⟩

/-- Over a noetherian ring, the source of a pseudo-isomorphism is finitely generated iff its target
is. -/
theorem finite_iff [IsNoetherianRing A] {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) :
    Module.Finite A M ↔ Module.Finite A N := by
  have := hf.isPseudoNull_ker.finite
  have := hf.isPseudoNull_coker.finite
  refine ⟨fun _ ↦ .of_submodule_quotient (LinearMap.range f), fun _ ↦ ?_⟩
  -- `M` is an extension of the submodule `range f` of `N` by `ker f`.
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker f ?_ ?_⟩
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq]
    exact Module.Finite.iff_fg.mp inferInstance

end IsPseudoIsomorphism

/-- The local criterion: over a noetherian ring, a map of finitely generated modules is a
pseudo-isomorphism iff it becomes bijective after localizing at every prime of height at most
one. -/
theorem isPseudoIsomorphism_iff_bijective_localizedModule_map [IsNoetherianRing A]
    [Module.Finite A M] [Module.Finite A N] {f : M →ₗ[A] N} :
    IsPseudoIsomorphism f ↔ ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height ≤ 1 →
      Function.Bijective (LocalizedModule.map 𝔭.asIdeal.primeCompl f) :=
  ⟨fun hf ↦ hf.bijective_localizedModule_map, .of_bijective_localizedModule_map⟩

/-- Over a noetherian ring, a composite of pseudo-isomorphisms is a pseudo-isomorphism. -/
theorem IsPseudoIsomorphism.comp [IsNoetherianRing A] {f : M →ₗ[A] N} {g : N →ₗ[A] P}
    (hg : IsPseudoIsomorphism g) (hf : IsPseudoIsomorphism f) : IsPseudoIsomorphism (g ∘ₗ f) := by
  have := hf.isPseudoNull_ker.finite
  have := hf.isPseudoNull_coker.finite
  have := hg.isPseudoNull_ker.finite
  have := hg.isPseudoNull_coker.finite
  have hloc (𝔭 : PrimeSpectrum A) (h𝔭 : 𝔭.asIdeal.height ≤ 1) :
      Function.Bijective (LocalizedModule.map 𝔭.asIdeal.primeCompl (g ∘ₗ f)) := by
    rw [LocalizedModule.map_comp, LinearMap.coe_comp]
    exact (hg.bijective_localizedModule_map 𝔭 h𝔭).comp (hf.bijective_localizedModule_map 𝔭 h𝔭)
  refine ⟨⟨.ker_comp f g, fun 𝔭 h𝔭 ↦ ?_⟩, ⟨.quotient_range_comp f g, fun 𝔭 h𝔭 ↦ ?_⟩⟩
  · exact (LinearMap.localizedMap_injective_iff_subsingleton_localized_ker _ _).mp (hloc 𝔭 h𝔭).1
  · exact (LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker _ _).mp
      (hloc 𝔭 h𝔭).2

/-- A product of two pseudo-isomorphisms is a pseudo-isomorphism. -/
theorem IsPseudoIsomorphism.prodMap {M' N' : Type*} [AddCommGroup M'] [Module A M']
    [AddCommGroup N'] [Module A N'] {f : M →ₗ[A] N} {g : M' →ₗ[A] N'}
    (hf : IsPseudoIsomorphism f) (hg : IsPseudoIsomorphism g) :
    IsPseudoIsomorphism (f.prodMap g) where
  isPseudoNull_ker := by
    -- The kernel of `f × g` is the product of the kernels.
    refine (hf.isPseudoNull_ker.prod hg.isPseudoNull_ker).of_surjective
      (LinearMap.codRestrict _ ((LinearMap.ker f).subtype.prodMap (LinearMap.ker g).subtype)
        fun x ↦ by simp) ?_
    rintro ⟨⟨x, y⟩, h⟩
    rw [LinearMap.ker_prodMap, Submodule.mem_prod] at h
    exact ⟨(⟨x, h.1⟩, ⟨y, h.2⟩), rfl⟩
  isPseudoNull_coker := by
    -- The cokernel of `f × g` is the product of the cokernels.
    refine (hf.isPseudoNull_coker.prod hg.isPseudoNull_coker).of_surjective
      (((LinearMap.range f).mapQ _ (LinearMap.inl A N N') fun n hn ↦ ?_).coprod
        ((LinearMap.range g).mapQ _ (LinearMap.inr A N N') fun n hn ↦ ?_)) ?_
    · obtain ⟨m, rfl⟩ := hn
      exact ⟨(m, 0), by simp⟩
    · obtain ⟨m, rfl⟩ := hn
      exact ⟨(0, m), by simp⟩
    · intro x
      obtain ⟨⟨n, n'⟩, rfl⟩ := Submodule.mkQ_surjective _ x
      refine ⟨(Submodule.Quotient.mk n, Submodule.Quotient.mk n'), ?_⟩
      simp [← Submodule.Quotient.mk_add]

/-- Over a noetherian domain, a pseudo-isomorphism restricts to a pseudo-isomorphism between the
torsion submodules. -/
theorem IsPseudoIsomorphism.restrict_torsion [IsDomain A] [IsNoetherianRing A] {f : M →ₗ[A] N}
    (hf : IsPseudoIsomorphism f) :
    IsPseudoIsomorphism
      (f.restrict (q := Submodule.torsion A N) f.le_comap_torsion) where
  isPseudoNull_ker := by
    -- The kernel of the restriction is a submodule of the kernel of `f`.
    refine hf.isPseudoNull_ker.of_injective (LinearMap.codRestrict _
      ((Submodule.torsion A M).subtype ∘ₗ Submodule.subtype _) fun x ↦ ?_)
      fun x y hxy ↦ Subtype.ext (Subtype.ext congr(($hxy : M)))
    exact congr(($(LinearMap.map_coe_ker _ x) : N))
  isPseudoNull_coker := by
    -- The cokernel of the restriction embeds into the cokernel of `f`: if `t` is killed by `a`
    -- and `t = f m`, then `a • m` lies in the kernel of `f`, which is torsion, so `m` is torsion.
    refine hf.isPseudoNull_coker.of_injective
      (Submodule.mapQ _ (LinearMap.range f) (Submodule.torsion A N).subtype ?_)
      ((injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_)
    · rintro _ ⟨m, rfl⟩
      exact ⟨m, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨m, hm⟩ := hx
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp t.property
    obtain ⟨b, hb⟩ := hf.isPseudoNull_ker.isTorsion (x := ⟨a • m, by
      rw [LinearMap.mem_ker, LinearMap.map_smul_of_tower, hm]
      exact congr(($ha : N))⟩)
    refine ⟨⟨m, (Submodule.mem_torsion_iff m).mpr ⟨b * a, ?_⟩⟩, Subtype.ext hm⟩
    rw [mul_smul]
    exact congr(($hb : M))

/-- Over a domain, the source of a pseudo-isomorphism is torsion iff its target is: the kernel
and the cokernel are pseudo-null, hence torsion. -/
theorem IsPseudoIsomorphism.isTorsion_iff [IsDomain A] {f : M →ₗ[A] N}
    (hf : IsPseudoIsomorphism f) : Module.IsTorsion A M ↔ Module.IsTorsion A N := by
  refine ⟨fun hM n ↦ ?_, fun hN m ↦ ?_⟩
  · -- Some `a` moves `n` into the range of `f`, and some `b` kills the preimage.
    obtain ⟨a, ha⟩ := hf.isPseudoNull_coker.isTorsion (x := Submodule.Quotient.mk n)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
    obtain ⟨m, hm⟩ := ha
    obtain ⟨b, hb⟩ := hM (x := m)
    exact ⟨b * a, by rw [mul_smul, ← hm, ← LinearMap.map_smul_of_tower, hb, map_zero]⟩
  · -- Some `a` moves `m` into the kernel of `f`, and some `b` kills it there.
    obtain ⟨a, ha⟩ := hN (x := f m)
    obtain ⟨b, hb⟩ := hf.isPseudoNull_ker.isTorsion (x := ⟨a • m, by
      rw [LinearMap.mem_ker, LinearMap.map_smul_of_tower, ha]⟩)
    exact ⟨b * a, by rw [mul_smul]; exact congr(($hb : M))⟩

/-- The multiplication criterion: over a noetherian ring, multiplication by `a` on a finitely
generated module `M` is a pseudo-isomorphism if `a` lies in no prime of height at most one in the
support of `M`. -/
theorem isPseudoIsomorphism_lsmul [IsNoetherianRing A] [Module.Finite A M] (a : A)
    (ha : ∀ 𝔭 ∈ Module.support A M, 𝔭.asIdeal.height ≤ 1 → a ∉ 𝔭.asIdeal) :
    IsPseudoIsomorphism (LinearMap.lsmul A M a) := by
  refine .of_bijective_localizedModule_map fun 𝔭 h𝔭 ↦ ?_
  by_cases hmem : 𝔭 ∈ Module.support A M
  · exact LocalizedModule.bijective_map_lsmul M (ha 𝔭 hmem h𝔭)
  · have := Module.notMem_support_iff.mp hmem
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩

/-- Let `N` be a finitely generated submodule of a module `M` over a noetherian ring, and let
`φ : M → N` restrict to multiplication by `a` on `N`. If `a` lies in no prime of height at most
one in the support of `N`, then `m ↦ (φ m, m mod N)` is a pseudo-isomorphism `M → N × M ⧸ N`. -/
theorem isPseudoIsomorphism_prod_mkQ [IsNoetherianRing A] {N : Submodule A M} [Module.Finite A N]
    {φ : M →ₗ[A] N} {a : A} (hφ : φ ∘ₗ N.subtype = LinearMap.lsmul A N a)
    (ha : ∀ 𝔭 ∈ Module.support A N, 𝔭.asIdeal.height ≤ 1 → a ∉ 𝔭.asIdeal) :
    IsPseudoIsomorphism (φ.prod N.mkQ) := by
  have hφa (n : N) : φ n = a • n := by simpa using congr($hφ n)
  -- The kernel lies in `N`, where `φ` is multiplication by `a`.
  have hkerN : LinearMap.ker (φ.prod N.mkQ) ≤ N := fun m hm ↦ by
    simpa using (Prod.ext_iff.mp hm).2
  -- The cokernel is a quotient of `N`: modulo the image, `(n, m mod N) ≡ (n - φ m, 0)`.
  let π : N →ₗ[A] (N × M ⧸ N) ⧸ LinearMap.range (φ.prod N.mkQ) :=
    (LinearMap.range (φ.prod N.mkQ)).mkQ ∘ₗ LinearMap.inl A N (M ⧸ N)
  have hπ : Function.Surjective π := by
    rintro ⟨⟨n, q⟩⟩
    obtain ⟨m, rfl⟩ := N.mkQ_surjective q
    refine ⟨n - φ m, (Submodule.Quotient.eq _).mpr ⟨-m, ?_⟩⟩
    simp
  have : Module.Finite A (LinearMap.ker (φ.prod N.mkQ)) :=
    .of_injective (Submodule.inclusion hkerN) (Submodule.inclusion_injective hkerN)
  have : Module.Finite A ((N × M ⧸ N) ⧸ LinearMap.range (φ.prod N.mkQ)) := .of_surjective π hπ
  refine ⟨isPseudoNull_of_mem_annihilator ha ?_
    (Module.support_subset_of_injective (Submodule.inclusion hkerN)
      (Submodule.inclusion_injective hkerN)),
    isPseudoNull_of_mem_annihilator ha ?_ (Module.support_subset_of_surjective π hπ)⟩
  · refine Module.mem_annihilator.mpr fun ⟨m, hm⟩ ↦ Subtype.ext ?_
    have h₁ : φ m = 0 := (Prod.ext_iff.mp hm).1
    have h₂ := hφa ⟨m, hkerN hm⟩
    simpa [h₁, eq_comm] using congr(($h₂ : M))
  · -- `a • (n, 0) = (φ n, n mod N)` lies in the image.
    refine Module.mem_annihilator.mpr fun x ↦ ?_
    obtain ⟨n, rfl⟩ := hπ x
    rw [← map_smul]
    simp only [π, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨n, by simp [hφa]⟩

/-- Prime avoidance for a pseudo-isomorphism `f : M → N` onto a finitely generated torsion module
over a noetherian ring: some `γ` kills `ker f` and `coker f` and lies in no prime of height at most
one in the support of `N`. -/
theorem IsPseudoIsomorphism.exists_mem_annihilator_notMem [IsNoetherianRing A] [Module.Finite A N]
    (hN : Module.IsTorsion A N) {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) :
    ∃ γ ∈ Module.annihilator A (LinearMap.ker f),
      γ ∈ Module.annihilator A (N ⧸ LinearMap.range f) ∧
        ∀ 𝔭 ∈ Module.support A N, 𝔭.asIdeal.height ≤ 1 → γ ∉ 𝔭.asIdeal := by
  -- None of the finitely many primes of height at most one in the support of `N` contains either
  -- annihilator, so none contains their intersection.
  have := hf.isPseudoNull_ker.finite
  have := hf.isPseudoNull_coker.finite
  obtain ⟨γ, hγJ, hγ⟩ := hN.exists_mem_forall_notMem_of_forall_not_le
    (I := Module.annihilator A (LinearMap.ker f) ⊓ Module.annihilator A (N ⧸ LinearMap.range f))
    fun 𝔭 _ hht hJ ↦ by
      rcases 𝔭.isPrime.inf_le.mp hJ with hJ | hJ
      · exact (hf.isPseudoNull_ker.one_lt_height
          (Module.mem_support_iff_of_finite.mpr hJ)).not_ge hht
      · exact (hf.isPseudoNull_coker.one_lt_height
          (Module.mem_support_iff_of_finite.mpr hJ)).not_ge hht
  exact ⟨γ, (Submodule.mem_inf.mp hγJ).1, (Submodule.mem_inf.mp hγJ).2, hγ⟩

/-- Over a noetherian ring, a pseudo-isomorphism `M → N` onto a finitely generated torsion module
can be reversed: there is a pseudo-isomorphism `N → M`. Without the torsion hypothesis the
statement fails: the inclusion of the maximal ideal of `ℤ_p⟦T⟧` is a pseudo-isomorphism, but there
is none in the other direction. -/
theorem IsPseudoIsomorphism.exists_reverse [IsNoetherianRing A] [Module.Finite A N]
    (hN : Module.IsTorsion A N) {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) :
    ∃ g : N →ₗ[A] M, IsPseudoIsomorphism g := by
  have := hf.finite_iff.mpr ‹Module.Finite A N›
  obtain ⟨γ, hker, hcoker, hγ⟩ := hf.exists_mem_annihilator_notMem hN
  refine ⟨f.scaledInverse hker hcoker, .of_bijective_localizedModule_map fun 𝔭 h𝔭 ↦ ?_⟩
  have hfloc := hf.bijective_localizedModule_map 𝔭 h𝔭
  by_cases hmem : 𝔭 ∈ Module.support A N
  · -- Here `γ` is a unit, and the scaled inverse is `γ²` times the inverse of `f`.
    have hγ𝔭 : γ * γ ∈ 𝔭.asIdeal.primeCompl :=
      Submonoid.mul_mem _ (hγ 𝔭 hmem h𝔭) (hγ 𝔭 hmem h𝔭)
    have := LocalizedModule.bijective_map_lsmul M hγ𝔭
    rw [← f.scaledInverse_comp hker hcoker, LocalizedModule.map_comp, LinearMap.coe_comp] at this
    exact (Function.Bijective.of_comp_iff _ hfloc).mp this
  · -- Here `N` vanishes, and so does `M`.
    have := Module.notMem_support_iff.mp hmem
    have : Subsingleton (LocalizedModule 𝔭.asIdeal.primeCompl M) := hfloc.1.subsingleton
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩

/-- Over a ring of Krull dimension at most one, such as a Dedekind domain, the pseudo-isomorphisms
are the bijective linear maps. -/
theorem isPseudoIsomorphism_iff_bijective [Ring.KrullDimLE 1 A] {f : M →ₗ[A] N} :
    IsPseudoIsomorphism f ↔ Function.Bijective f := by
  refine ⟨fun hf ↦ ⟨?_, ?_⟩, .of_bijective⟩
  · rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
      ← isPseudoNull_iff_subsingleton (A := A)]
    exact hf.isPseudoNull_ker
  · rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
      ← isPseudoNull_iff_subsingleton (A := A)]
    exact hf.isPseudoNull_coker

/-- Over a noetherian local ring of dimension two with finite residue field, for example the
Iwasawa algebra `O⟦T⟧` of a complete discrete valuation ring `O` with finite residue field, a map
is a pseudo-isomorphism iff its kernel and cokernel are finite. -/
theorem isPseudoIsomorphism_iff_finite [IsLocalRing A] [IsNoetherianRing A]
    [Finite (IsLocalRing.ResidueField A)] (hdim : ringKrullDim A = 2) {f : M →ₗ[A] N} :
    IsPseudoIsomorphism f ↔ Finite (LinearMap.ker f) ∧ Finite (N ⧸ LinearMap.range f) :=
  ⟨fun hf ↦ ⟨(isPseudoNull_iff_finite hdim).mp hf.isPseudoNull_ker,
      (isPseudoNull_iff_finite hdim).mp hf.isPseudoNull_coker⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨(isPseudoNull_iff_finite hdim).mpr h₁, (isPseudoNull_iff_finite hdim).mpr h₂⟩⟩

section EulerQuotient

variable [IsLocalRing A] [IsNoetherianRing A] [Finite (IsLocalRing.ResidueField A)]
  (hdim : ringKrullDim A = 2) {f : M →ₗ[A] N} (r : A)

include hdim

/-- Over a noetherian local ring of dimension two with finite residue field, such as `O⟦T⟧`, a
pseudo-isomorphism `M → N` preserves the finiteness of the `r`-torsion: `M[r]` is finite iff
`N[r]` is. -/
theorem IsPseudoIsomorphism.finite_torsionBy_iff (hf : IsPseudoIsomorphism f) :
    Finite (Submodule.torsionBy A M r) ↔ Finite (Submodule.torsionBy A N r) :=
  have := ((isPseudoIsomorphism_iff_finite hdim).1 hf).1
  have := ((isPseudoIsomorphism_iff_finite hdim).1 hf).2
  finite_torsionBy_iff_of_finite_ker_of_finite_coker r f

/-- Over a noetherian local ring of dimension two with finite residue field, such as `O⟦T⟧`, a
pseudo-isomorphism `M → N` preserves the finiteness of the cokernel of multiplication by `r`:
`M ⧸ rM` is finite iff `N ⧸ rN` is. -/
theorem IsPseudoIsomorphism.finite_quotSMulTop_iff (hf : IsPseudoIsomorphism f) :
    Finite (QuotSMulTop r M) ↔ Finite (QuotSMulTop r N) :=
  have := ((isPseudoIsomorphism_iff_finite hdim).1 hf).1
  have := ((isPseudoIsomorphism_iff_finite hdim).1 hf).2
  finite_quotSMulTop_iff_of_finite_ker_of_finite_coker r f

/-- **The Euler quotient is invariant under pseudo-isomorphism.** Over a noetherian local ring of
dimension two with finite residue field, such as `O⟦T⟧`, a pseudo-isomorphism `M → N` satisfies
`#(M ⧸ rM) / #M[r] = #(N ⧸ rN) / #N[r]` for every scalar `r`. Both sides are `0` when the torsion
groups are infinite. For `r = ω_n` this lets the Euler quotient `#(M ⧸ ω_n M) / #M[ω_n]` of a
finitely generated module be computed on an elementary module, while the finiteness of the
coinvariants `M ⧸ ω_n M` and of the invariants `M[ω_n]` transfers by
`IsPseudoIsomorphism.finite_quotSMulTop_iff` and `IsPseudoIsomorphism.finite_torsionBy_iff`;
the individual orders need not agree. -/
theorem IsPseudoIsomorphism.natCard_quotSMulTop_div_natCard_torsionBy_eq
    (hf : IsPseudoIsomorphism f) :
    (Nat.card (QuotSMulTop r M) : ℚ) / Nat.card (Submodule.torsionBy A M r) =
      Nat.card (QuotSMulTop r N) / Nat.card (Submodule.torsionBy A N r) :=
  have := ((isPseudoIsomorphism_iff_finite hdim).1 hf).1
  have := ((isPseudoIsomorphism_iff_finite hdim).1 hf).2
  natCard_quotSMulTop_div_natCard_torsionBy_eq_of_finite_ker_of_finite_coker r f

end EulerQuotient

/-- A pseudo-isomorphism of modules over a finite `A`-algebra `B` remains a pseudo-isomorphism
after restricting scalars to `A`. -/
theorem IsPseudoIsomorphism.restrictScalars (A : Type*) {B M N : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    {f : M →ₗ[B] N} (hf : IsPseudoIsomorphism f) :
    IsPseudoIsomorphism (f.restrictScalars A) :=
  ⟨(hf.isPseudoNull_ker.restrictScalars A).of_surjective
      (LinearEquiv.ofEq _ _ (LinearMap.ker_restrictScalars A f).symm).toLinearMap
      (LinearEquiv.ofEq _ _ (LinearMap.ker_restrictScalars A f).symm).surjective,
    (hf.isPseudoNull_coker.restrictScalars A).of_surjective
      (Submodule.quotEquivOfEq _ _ (LinearMap.range_restrictScalars (R := A) f).symm).toLinearMap
      (Submodule.quotEquivOfEq _ _ (LinearMap.range_restrictScalars (R := A) f).symm).surjective⟩

open PowerSeries in
-- Over `Λ = ℤ_p⟦T⟧`, multiplication by `p` on `Λ ⧸ (T) ≅ ℤ_p` is a pseudo-isomorphism, although
-- its cokernel `𝔽_p` is nonzero: the support of `Λ ⧸ (T)` contains no height-one prime through
-- `p`, since a prime containing `p` and `T` has height two.
example (p : ℕ) [Fact p.Prime] :
    IsPseudoIsomorphism
        (LinearMap.lsmul ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) (C (p : ℤ_[p]))) ∧
      ¬ Function.Surjective
        (LinearMap.lsmul ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) (C (p : ℤ_[p]))) := by
  refine ⟨isPseudoIsomorphism_lsmul _ fun 𝔭 h𝔭 hht hp ↦ ?_, fun h ↦ ?_⟩
  · rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient,
      Ideal.span_singleton_le_iff_mem] at h𝔭
    exact (PadicInt.one_lt_height_of_C_p_mem_of_X_mem hp h𝔭).not_ge hht
  · -- The constant coefficient of an element of `p • (Λ ⧸ (T))` is divisible by `p`.
    obtain ⟨y, hy⟩ := h (Ideal.Quotient.mk _ 1)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.lsmul_apply, ← Ideal.Quotient.mk_eq_mk, ← Ideal.Quotient.mk_eq_mk,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul,
      Ideal.mem_span_singleton] at hy
    obtain ⟨z, hz⟩ := hy
    have := congrArg constantCoeff hz
    simp only [map_sub, map_mul, constantCoeff_C, map_one, constantCoeff_X, zero_mul] at this
    exact (PadicInt.irreducible_p (p := p)).not_isUnit
      (.of_mul_eq_one (constantCoeff y) (by linear_combination this))

open PowerSeries IsLocalRing in
-- Over `Λ = ℤ_p⟦T⟧`, the inclusion of the maximal ideal `𝔪 = (p, T)` is a pseudo-isomorphism,
-- but no linear map `Λ → 𝔪` is one, so the torsion hypothesis of
-- `IsPseudoIsomorphism.exists_reverse` cannot be dropped. A map `Λ → 𝔪` is multiplication by
-- some `m ∈ 𝔪`; for `m = 0` its kernel `Λ` is not torsion, and otherwise, by Krull's principal
-- ideal theorem, a prime of height one minimal over `(m)` lies in the support of its cokernel.
example (p : ℕ) [Fact p.Prime] :
    IsPseudoIsomorphism (maximalIdeal ℤ_[p]⟦X⟧).subtype ∧
      ∀ g : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] maximalIdeal ℤ_[p]⟦X⟧, ¬ IsPseudoIsomorphism g := by
  -- A prime containing the maximal ideal `(p, X)` has height two.
  have hp : C (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p]⟦X⟧ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_C]
    exact PadicInt.irreducible_p.not_isUnit
  have hX : X ∈ maximalIdeal ℤ_[p]⟦X⟧ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  have hm (𝔭 : Ideal ℤ_[p]⟦X⟧) [𝔭.IsPrime] (h : maximalIdeal ℤ_[p]⟦X⟧ ≤ 𝔭) : 1 < 𝔭.height :=
    PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h hp) (h hX)
  refine ⟨⟨?_, ?_⟩, fun g hg ↦ ?_⟩
  · rw [Submodule.ker_subtype]
    exact .of_subsingleton
  · rw [Submodule.range_subtype, isPseudoNull_quotient_iff]
    exact fun 𝔭 h𝔭 ↦ hm 𝔭.asIdeal h𝔭
  -- A linear map `g : Λ → 𝔪` is multiplication by `m = g 1`.
  set m : ℤ_[p]⟦X⟧ := (g 1 : ℤ_[p]⟦X⟧)
  have hg' (y : ℤ_[p]⟦X⟧) : (g y : ℤ_[p]⟦X⟧) = y * m := by
    simpa using congrArg Subtype.val (g.map_smul y 1)
  by_cases hm0 : m = 0
  · -- If `m = 0` then `ker g = Λ` is not torsion.
    obtain ⟨⟨s, hs⟩, hs1⟩ := hg.isPseudoNull_ker.isTorsion (x := ⟨1, Subtype.ext hm0⟩)
    exact nonZeroDivisors.ne_zero hs (by simpa using congrArg Subtype.val hs1)
  · -- Otherwise a height-one prime `𝔭` minimal over `(m)` lies in the support of `coker g`.
    have hmu : Ideal.span {m} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]
      exact (mem_maximalIdeal _).mp (g 1).property
    obtain ⟨𝔭, h𝔭⟩ := Ideal.nonempty_minimalPrimes hmu
    have := h𝔭.1.1
    have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ h𝔭
    obtain ⟨x, hx𝔪, hx𝔭⟩ : ∃ x ∈ maximalIdeal ℤ_[p]⟦X⟧, x ∉ 𝔭 := by
      by_contra! h
      exact (hm 𝔭 h).not_ge hht
    refine (hg.isPseudoNull_coker.one_lt_height (𝔭 := ⟨𝔭, this⟩)
      (Module.mem_support_iff_of_finite.mpr fun r hr ↦ ?_)).not_ge hht
    obtain ⟨y, hy⟩ : r • (⟨x, hx𝔪⟩ : maximalIdeal ℤ_[p]⟦X⟧) ∈ LinearMap.range g := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      exact Module.mem_annihilator.mp hr _
    have hrx : r * x ∈ 𝔭 := by
      have := congrArg Subtype.val hy
      rw [hg'] at this
      simp only [Submodule.coe_smul, smul_eq_mul] at this
      exact this ▸ Ideal.mul_mem_left _ y (h𝔭.1.2 (Ideal.mem_span_singleton_self m))
    exact (h𝔭.1.1.mem_or_mem hrx).resolve_right hx𝔭

end TauCeti.Iwasawa

end
