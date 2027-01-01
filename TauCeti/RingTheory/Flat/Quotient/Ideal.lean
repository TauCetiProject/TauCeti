/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.DirectSum.Finsupp
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Tensor products against projective modules over a quotient ring

Let `A` be a commutative ring, `I` an ideal of `A` and `N` an `A`-module for which the map
`N ⊗[A] I → N ⊗[A] A` is injective, that is, `Tor₁^A(N, A ⧸ I) = 0`. Then `Tor₁^A(N, P)`
vanishes for every projective `A ⧸ I`-module `P`, in the following form: for every short exact
sequence `0 → K → M → P → 0` of `A`-modules whose cokernel `P` is a projective `A ⧸ I`-module, the
map `N ⊗[A] K → N ⊗[A] M` is injective
(`LinearMap.lTensor_injective_of_exact_of_projective_quotient`).

This is the injectivity that Mathlib's `LinearMap.lTensor_injective_of_exact_of_flat` gives for a
flat cokernel, now for a cokernel that is only projective over `A ⧸ I`, at the price of the single
hypothesis on `N` and `I`. Every flat `N` satisfies that hypothesis, and so does every `N` on
which `π` is a nonzerodivisor when `I = (π)` is principal
(`IsSMulRegular.span_singleton_subtype_rTensor_injective`, transported to `lTensor` by
`LinearMap.lTensor_inj_iff_rTensor_inj`). For `π` a natural number and `N` an `A`-algebra this is
`Ideal.span_natCast_subtype_lTensor_injective`. The motivating case is `A = W(R)` and
`N = W(R')` for perfect rings `R → R'` of characteristic `p`, with `π = p`: `W(R')` is not flat
over `W(R)` in general, but it has no `p`-torsion. Filtrations of `W(R)`-modules whose graded
pieces are projective over `R = W(R) ⧸ p` therefore base change along `W(R) → W(R')` piece by
piece. The statements are phrased through injectivity rather than through `Tor`, so the modules
may live in any universe.

The proof reduces to a free `A ⧸ I`-module, by adding a complement of `P` in a free module to
`M`. For `P = ι →₀ A ⧸ I`, choose lifts `e i ∈ M` of the basis vectors; then `M` is the cokernel
of the map `(ι →₀ I) → K × (ι →₀ A)` sending `b` to `(∑ bᵢ eᵢ, -b)`, and tensoring this
presentation with `N` exhibits the kernel of `N ⊗ K → N ⊗ M` inside the image of
`N ⊗ (ι →₀ I) → N ⊗ (ι →₀ A)`, which is injective (`LinearMap.lTensor_mapRange_injective`).

## Main results

* `LinearMap.lTensor_injective_of_exact_of_projective_quotient`: if `N ⊗ I → N ⊗ A` is injective
  and `0 → K → M → P → 0` is exact with `P` projective over `A ⧸ I`, then `N ⊗ K → N ⊗ M` is
  injective.
* `Ideal.span_natCast_subtype_lTensor_injective`: the hypothesis on `N` and `I` holds if `I = (n)`
  for a natural number `n` and `N` is an `A`-algebra that embeds in `N[1/n]`.
-/

public section

open TensorProduct Function

/-- If an `R`-algebra `S` embeds in `S[1/n]`, that is, if multiplication by the natural number `n`
is injective on `S`, then the map `S ⊗[R] (n) → S ⊗[R] R` is injective. -/
theorem Ideal.span_natCast_subtype_lTensor_injective {R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] {n : ℕ} [FaithfulSMul S (Localization.Away (n : S))] :
    Injective ((Ideal.span {(n : R)}).subtype.lTensor S) :=
  (LinearMap.lTensor_inj_iff_rTensor_inj _ _).2 <|
    IsSMulRegular.span_singleton_subtype_rTensor_injective <|
      (isSMulRegular_algebraMap_iff S).1 <| by
        rw [map_natCast]
        exact IsLocalization.Away.isSMulRegular_of_faithfulSMul _ (Localization.Away (n : S))

namespace LinearMap

variable {A : Type*} [CommRing A] {N : Type*} [AddCommGroup N] [Module A N]

variable (I : Ideal A)

omit [AddCommGroup N] [Module A N] in
/-- A presentation of `M` from `0 → K → M → ι →₀ A ⧸ I → 0`: with `c` the map sending the basis
of `ι →₀ A` to lifts of the basis of `ι →₀ A ⧸ I`, the sequence
`ι →₀ I → K × (ι →₀ A) → M → 0`, `b ↦ (∑ bᵢ eᵢ, -b)` and `(k, a) ↦ g k + c a`, is exact. -/
private theorem exists_presentation {ι K M : Type*} [AddCommGroup K] [Module A K] [AddCommGroup M]
    [Module A M] (f : M →ₗ[A] ι →₀ A ⧸ I) (hf : Surjective f) (g : K →ₗ[A] M) (hg : Injective g)
    (H : Exact g f) : ∃ (c : (ι →₀ A) →ₗ[A] M) (φ : (ι →₀ I) →ₗ[A] K × (ι →₀ A)),
      Surjective (g.coprod c) ∧ Exact φ (g.coprod c) ∧
        snd A K (ι →₀ A) ∘ₗ φ = -Finsupp.mapRange.linearMap I.subtype := by
  classical
  -- Lifts `e i ∈ M` of the basis vectors, and the map `c : (ι →₀ A) → M` they define.
  choose e he using fun i ↦ hf (Finsupp.single i 1)
  set c : (ι →₀ A) →ₗ[A] M := Finsupp.linearCombination A e
  set incl : (ι →₀ I) →ₗ[A] ι →₀ A := Finsupp.mapRange.linearMap I.subtype
  have hfc (a : ι →₀ A) : f (c a) = Finsupp.mapRange (Ideal.Quotient.mk I) (map_zero _) a := by
    have : f ∘ₗ c = Finsupp.mapRange.linearMap (Ideal.Quotient.mkₐ A I).toLinearMap := by
      ext i a
      simp [c, he]
    exact congr($this a)
  -- `c` maps `ι →₀ I` into `K`.
  have hrange (b : ι →₀ I) : c (incl b) ∈ range g := by
    rw [← H.linearMap_ker_eq, mem_ker, hfc]
    ext i
    simp [incl, Ideal.Quotient.eq_zero_iff_mem]
  let φ₁ : (ι →₀ I) →ₗ[A] K :=
    (LinearEquiv.ofInjective g hg).symm.toLinearMap ∘ₗ (c ∘ₗ incl).codRestrict (range g) hrange
  have hgφ₁ (b : ι →₀ I) : g (φ₁ b) = c (incl b) := by
    simp [φ₁, LinearEquiv.ofInjective_symm_apply]
  refine ⟨c, φ₁.prod (-incl), fun m ↦ ?_, exact_iff.2 (le_antisymm ?_ (range_le_ker_iff.2 ?_)),
    LinearMap.snd_comp_prod _ _⟩
  · obtain ⟨a, ha⟩ := Finsupp.mapRange_surjective (Ideal.Quotient.mk I) (map_zero _)
      Ideal.Quotient.mk_surjective (f m)
    obtain ⟨k, hk⟩ : m - c a ∈ range g := by
      rw [← H.linearMap_ker_eq, mem_ker, map_sub, hfc, ha, sub_self]
    exact ⟨(k, a), by simp [hk]⟩
  · rintro ⟨k, a⟩ hka
    rw [mem_ker, coprod_apply] at hka
    have ha : ∀ i, a i ∈ I := fun i ↦ by
      have : f (c a) = 0 := by
        rw [eq_neg_of_add_eq_zero_right hka, map_neg, H.apply_apply_eq_zero, neg_zero]
      rw [hfc] at this
      simpa [Ideal.Quotient.eq_zero_iff_mem] using congr($this i)
    let b : ι →₀ I := Finsupp.ofSupportFinite (fun i ↦ ⟨a i, ha i⟩)
      (a.support.finite_toSet.subset fun i hi ↦ by
        simpa [Finsupp.mem_support_iff, Subtype.ext_iff] using hi)
    have hb : incl b = a := by ext i; simp [incl, b, Finsupp.ofSupportFinite_coe]
    refine ⟨-b, Prod.ext (hg ?_) ?_⟩
    · simp [hgφ₁, hb, eq_neg_of_add_eq_zero_left hka]
    · simp [hb]
  · ext b
    simp [hgφ₁]

/-- The case of a free `A ⧸ I`-module `ι →₀ A ⧸ I` of
`LinearMap.lTensor_injective_of_exact_of_projective_quotient`. -/
private theorem lTensor_injective_of_exact_finsupp (hI : Injective (I.subtype.lTensor N))
    {ι K M : Type*} [AddCommGroup K] [Module A K] [AddCommGroup M] [Module A M]
    (f : M →ₗ[A] ι →₀ A ⧸ I) (hf : Surjective f) (g : K →ₗ[A] M) (hg : Injective g)
    (H : Exact g f) : Injective (g.lTensor N) := by
  obtain ⟨c, φ, hψ, hφψ, hsnd⟩ := exists_presentation I f hf g hg H
  -- Tensor the presentation with `N`: the kernel of `N ⊗ K → N ⊗ M` comes from `N ⊗ (ι →₀ I)`,
  -- whose map to `N ⊗ (ι →₀ A)` is injective.
  have hT := lTensor_exact N hφψ hψ
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
  obtain ⟨s, hs⟩ : (inl A K (ι →₀ A)).lTensor N t ∈ range (φ.lTensor N) := by
    rw [← hT.linearMap_ker_eq, mem_ker, ← lTensor_comp_apply, coprod_inl]
    exact ht
  have hs0 : s = 0 := by
    refine lTensor_mapRange_injective hI ?_
    simpa [← lTensor_comp_apply, hsnd] using congr((snd A K (ι →₀ A)).lTensor N $hs).symm
  simpa [hs0, ← lTensor_comp_apply, eq_comm] using congr((fst A K (ι →₀ A)).lTensor N $hs)

/-- **Tensor products against projective modules over `A ⧸ I`.** If `N ⊗[A] I → N ⊗[A] A` is
injective, then for every short exact sequence `0 → K → M → P → 0` of `A`-modules in which `P` is
a projective `A ⧸ I`-module, the map `N ⊗[A] K → N ⊗[A] M` is injective: `Tor₁^A(N, P) = 0`. -/
theorem lTensor_injective_of_exact_of_projective_quotient (hI : Injective (I.subtype.lTensor N))
    {K M P : Type*} [AddCommGroup K] [Module A K] [AddCommGroup M] [Module A M] [AddCommGroup P]
    [Module A P] [Module (A ⧸ I) P] [IsScalarTower A (A ⧸ I) P] [Module.Projective (A ⧸ I) P]
    (f : M →ₗ[A] P) (hf : Surjective f) (g : K →ₗ[A] M) (hg : Injective g) (H : Exact g f) :
    Injective (g.lTensor N) := by
  -- Add to `M` a complement `L` of `P` in the free module `P →₀ A ⧸ I`.
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := A ⧸ I) (P := P)).1 inferInstance
  set r : (P →₀ A ⧸ I) →ₗ[A ⧸ I] P := Finsupp.linearCombination (A ⧸ I) (_root_.id : P → P)
  have hrs (x : P) : r (s x) = x := LinearMap.congr_fun hs x
  let L : Submodule (A ⧸ I) (P →₀ A ⧸ I) := ker r
  let f' : M × L →ₗ[A] P →₀ A ⧸ I :=
    (s.restrictScalars A ∘ₗ f).coprod (L.subtype.restrictScalars A)
  have hf' : Surjective f' := by
    intro x
    obtain ⟨m, hm⟩ := hf (r x)
    refine ⟨(m, ⟨x - s (r x), by simp [L, hrs]⟩), ?_⟩
    simp [f', hm]
  have H' : Exact (inl A M L ∘ₗ g) f' := by
    refine exact_iff.2 (le_antisymm ?_ (range_le_ker_iff.2 ?_))
    · rintro ⟨m, l⟩ hml
      simp only [f', mem_ker, coprod_apply, comp_apply, coe_restrictScalars,
        Submodule.coe_subtype] at hml
      have hfm : f m = 0 := by
        have h := congr(r $hml)
        rwa [map_add, hrs, mem_ker.1 l.property, add_zero, map_zero] at h
      obtain ⟨k, rfl⟩ := (H m).1 hfm
      have hl : l = 0 := Subtype.ext (by simpa [hfm] using hml)
      exact ⟨k, by simp [hl]⟩
    · ext k
      simp [f', H.apply_apply_eq_zero]
  have h := lTensor_injective_of_exact_finsupp (ι := P) (K := K) (M := M × L) I hI f' hf'
    (inl A M L ∘ₗ g) (inl_injective.comp hg) H'
  rw [lTensor_comp, coe_comp] at h
  exact h.of_comp

end LinearMap
