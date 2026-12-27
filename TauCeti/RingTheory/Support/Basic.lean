/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Support

public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Module

import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.Tactic.ENatToNat
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Localization.Annihilator

/-!
# Primes of small height in the support of a torsion module

A finitely generated torsion module `M` over a noetherian ring `A` vanishes at every minimal prime
of `A`, so every prime of height at most one in its support is minimal over the annihilator of
`M`. Hence there are only finitely many such primes
(`Module.IsTorsion.finite_setOf_mem_support_height_le_one`). Over a noetherian normal domain these
are the height-one primes at which the characteristic divisor of `M` is supported, and the
finiteness is what makes prime avoidance available for them
(`Module.IsTorsion.exists_mem_forall_notMem_of_forall_not_le`).

The localization of `M` at a prime of height at most one is a finitely generated module over a
noetherian local ring of dimension at most one, killed by a non-zero-divisor, so it has finite
length (`Module.IsTorsion.isFiniteLength_localizedModule`). These local lengths are the
multiplicities of the characteristic divisor.

Every prime in the support of a finite product `∏ᵢ A ⧸ 𝔭 ^ nᵢ` contains `𝔭`
(`Module.le_of_mem_support_pi_quotient_pow`).

A finite module each of whose elements is killed by an element outside a prime `P` is killed by a
single element outside `P` (`Module.exists_notMem_forall_smul_eq_zero`).

A surjection `q : M → N` whose localizations at a prime `P` have isomorphic targets `Mₚ ≅ Nₚ`, with
`Nₚ` finite, has kernel vanishing at `P` (`Module.notMem_support_ker_of_isLocalizedModule`): the
localized surjection `Mₚ → Nₚ` is injective because a finite module over a commutative ring has
no surjection onto it from a module isomorphic to it with nonzero kernel (the Orzech property).

An `A`-module whose annihilator quotient `A ⧸ Module.annihilator A M` is Artinian has finite support
(`Module.finite_support_of_isArtinianRing_quotient_annihilator`), and in particular every module
that is finite as a set has finite support (`Module.finite_support_of_finite`). The support of a
binary product of `A`-modules is the union of their supports (`Module.support_prod`). If every
cyclic submodule of `M` is Artinian, every prime in `Module.support A M` is maximal
(`Module.isMaximal_of_mem_support_of_isArtinian_span_singleton`). For any prime `P` and module
`M`, a fraction `x / s` in `LocalizedModule.AtPrime P M` vanishes if and only if
`(A ∙ x).annihilator ≰ P` (`LocalizedModule.mk_eq_zero_iff_not_annihilator_le`), and `(b • x) / s`
vanishes if and only if some element outside `P` multiplies `b` into `(A ∙ x).annihilator`
(`LocalizedModule.mk_smul_eq_zero_iff`).
-/

public section

namespace Module.IsTorsion

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- A torsion module vanishes at every minimal prime of the ring: elements of a minimal prime are
zero divisors. -/
theorem notMem_support_of_mem_minimalPrimes (hM : Module.IsTorsion A M) {𝔭 : PrimeSpectrum A}
    (h𝔭 : 𝔭.asIdeal ∈ minimalPrimes A) : 𝔭 ∉ Module.support A M := by
  refine Module.notMem_support_iff'.mpr fun m ↦ ?_
  obtain ⟨⟨s, hs⟩, hsm⟩ := @hM m
  exact ⟨s, fun h ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h h𝔭 hs, hsm⟩

/-- A finitely generated torsion module over a noetherian ring has only finitely many primes of
height at most one in its support. -/
theorem finite_setOf_mem_support_height_le_one [IsNoetherianRing A] [Module.Finite A M]
    (hM : Module.IsTorsion A M) :
    {𝔭 ∈ Module.support A M | 𝔭.asIdeal.height ≤ 1}.Finite := by
  -- Every such prime is minimal over the annihilator of `M`: a prime strictly below it has
  -- height zero, so it is a minimal prime of `A`, where `M` vanishes.
  have hinj : Function.Injective (PrimeSpectrum.asIdeal (R := A)) := fun _ _ h ↦ PrimeSpectrum.ext h
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing A (Module.annihilator A M)).preimage
    hinj.injOn).subset ?_
  rintro 𝔭 ⟨hmem, hht⟩
  refine ⟨⟨𝔭.isPrime, Module.mem_support_iff_of_finite.mp hmem⟩, fun 𝔮 ⟨h𝔮, hann⟩ hle ↦ ?_⟩
  by_contra hne
  have hlt : 𝔮 < 𝔭.asIdeal := lt_of_le_of_ne hle fun h ↦ hne (h ▸ le_rfl)
  have h0 : 𝔮.height = 0 := by
    have := (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hht
    generalize 𝔮.height = n at this ⊢
    enat_to_nat
    omega
  exact hM.notMem_support_of_mem_minimalPrimes (𝔭 := ⟨𝔮, h𝔮⟩) (Ideal.height_eq_zero_iff.mp h0)
    (Module.mem_support_iff_of_finite.mpr hann)

/-- Prime avoidance for the primes of height at most one in the support of a finitely generated
torsion module over a noetherian ring: an ideal contained in none of them has an element lying in
none of them. -/
theorem exists_mem_forall_notMem_of_forall_not_le [IsNoetherianRing A] [Module.Finite A M]
    (hM : Module.IsTorsion A M) {I : Ideal A}
    (hI : ∀ 𝔭 ∈ Module.support A M, 𝔭.asIdeal.height ≤ 1 → ¬ I ≤ 𝔭.asIdeal) :
    ∃ a ∈ I, ∀ 𝔭 ∈ Module.support A M, 𝔭.asIdeal.height ≤ 1 → a ∉ 𝔭.asIdeal := by
  by_contra! h
  obtain ⟨_, ⟨𝔭, ⟨hmem, hht⟩, rfl⟩, hle⟩ :=
    (Ideal.subset_union_prime_finite (f := id)
      (hM.finite_setOf_mem_support_height_le_one.image PrimeSpectrum.asIdeal) ⊥ ⊥
      fun _ ⟨𝔭, _, h⟩ _ _ ↦ h ▸ 𝔭.isPrime).mp fun x hx ↦ by
        obtain ⟨𝔭, hmem, hht, hx𝔭⟩ := h x hx
        exact Set.mem_biUnion (Set.mem_image_of_mem _ ⟨hmem, hht⟩) hx𝔭
  exact hI 𝔭 hmem hht hle

/-- The localization of a finitely generated torsion module over a noetherian ring at a prime of
height at most one has finite length. -/
theorem isFiniteLength_localizedModule [IsNoetherianRing A] [Module.Finite A M]
    (hM : Module.IsTorsion A M) {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height ≤ 1) :
    IsFiniteLength (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M) := by
  have : Ring.KrullDimLE 1 (Localization.AtPrime 𝔭.asIdeal) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭.asIdeal]
    exact_mod_cast h𝔭
  -- A non-zero-divisor `s` kills `M`, and its image kills the localization.
  obtain ⟨s, hsM, hs⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  rw [SetLike.mem_coe, Submodule.annihilator_top] at hsM
  refine TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator
    (IsLocalizedModule.map_annihilator_le 𝔭.asIdeal.primeCompl _
      (LocalizedModule.mkLinearMap 𝔭.asIdeal.primeCompl M) (Ideal.mem_map_of_mem _ hsM)) ?_
  exact IsLocalization.map_nonZeroDivisors_le 𝔭.asIdeal.primeCompl _
    (Submonoid.mem_map_of_mem _ hs)

end Module.IsTorsion

namespace Module

variable {A : Type*} [CommRing A]

/-- A prime in the support of `∏ᵢ A ⧸ 𝔭 ^ nᵢ` contains `𝔭`. -/
theorem le_of_mem_support_pi_quotient_pow {ι : Type*} [Finite ι] {𝔭 : Ideal A}
    {n : ι → ℕ} {𝔮 : PrimeSpectrum A} (h : 𝔮 ∈ Module.support A (∀ i, A ⧸ 𝔭 ^ n i)) :
    𝔭 ≤ 𝔮.asIdeal := by
  have := Fintype.ofFinite ι
  rw [Module.mem_support_iff_of_finite, Module.annihilator_pi, ← Finset.inf_univ_eq_iInf,
    𝔮.isPrime.inf_le'] at h
  obtain ⟨i, -, hi⟩ := h
  rw [Ideal.annihilator_quotient] at hi
  exact Ideal.IsPrime.le_of_pow_le hi

/-- A finite module each of whose elements is killed by an element outside the prime `P` is
killed by a single element outside `P`: the module vanishes at `P`, so its annihilator is not
contained in `P`. -/
theorem exists_notMem_forall_smul_eq_zero {P : Ideal A} [P.IsPrime] (M : Type*)
    [AddCommGroup M] [Module A M] [Module.Finite A M] (h : ∀ m : M, ∃ r ∉ P, r • m = 0) :
    ∃ r ∉ P, ∀ m : M, r • m = 0 := by
  have hP := (Module.notMem_support_iff' (p := ⟨P, inferInstance⟩)).mpr h
  rw [Module.mem_support_iff_of_finite, not_le_iff_exists_mem_notMem] at hP
  obtain ⟨r, hr, hrP⟩ := hP
  exact ⟨r, hrP, Module.mem_annihilator.mp hr⟩

/-- **A surjection that localizes to a map between isomorphic modules is injective at the prime.**
Let `q : M → N` be a surjective `A`-linear map, and let `f : M → M'` and `g : N → N'` be
localizations at a prime `P`, with `Aₚ` the localization of `A` at `P`. If `M'` and `N'` are
isomorphic `Aₚ`-modules and `N'` is finite over `Aₚ`, then the kernel of `q` vanishes at `P`. -/
theorem notMem_support_ker_of_isLocalizedModule {P : Ideal A} [P.IsPrime] (Aₚ : Type*)
    [CommRing Aₚ] [Algebra A Aₚ] [IsLocalization.AtPrime Aₚ P] {M N M' N' : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup M'] [Module A M']
    [Module Aₚ M'] [IsScalarTower A Aₚ M'] [AddCommGroup N'] [Module A N'] [Module Aₚ N']
    [IsScalarTower A Aₚ N'] [Module.Finite Aₚ N'] (f : M →ₗ[A] M')
    [IsLocalizedModule P.primeCompl f] (g : N →ₗ[A] N') [IsLocalizedModule P.primeCompl g]
    {q : M →ₗ[A] N} (hq : Function.Surjective q) (e : M' ≃ₗ[Aₚ] N') :
    ⟨P, ‹_›⟩ ∉ Module.support A (LinearMap.ker q) := by
  let qₚ := IsLocalizedModule.mapExtendScalars P.primeCompl f g Aₚ q
  have hinj : Function.Injective qₚ := OrzechProperty.injective_of_surjective_of_injective
    e.toLinearMap qₚ e.injective (IsLocalizedModule.map_surjective P.primeCompl f g q hq)
  refine Module.notMem_support_iff'.mpr fun ⟨m, hm⟩ ↦ ?_
  have hfm : f m = 0 := hinj <| by
    simp [qₚ, IsLocalizedModule.mapExtendScalars, LinearMap.mem_ker.mp hm]
  obtain ⟨⟨r, hr⟩, hrm⟩ := (IsLocalizedModule.eq_zero_iff P.primeCompl f).mp hfm
  exact ⟨r, hr, Subtype.ext hrm⟩

/-- The support of a product of two `A`-modules is the union of their supports. -/
@[simp]
theorem support_prod {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] :
    Module.support A (M × N) = Module.support A M ∪ Module.support A N :=
  Module.support_of_exact (f := LinearMap.inl A M N) (g := LinearMap.snd A M N)
    .inl_snd LinearMap.inl_injective Prod.snd_surjective

/-- An `A`-module whose annihilator quotient `A ⧸ Module.annihilator A M` is Artinian has finite
support in `PrimeSpectrum A`. -/
theorem finite_support_of_isArtinianRing_quotient_annihilator {M : Type*}
    [AddCommGroup M] [Module A M] [IsArtinianRing (A ⧸ Module.annihilator A M)] :
    (Module.support A M).Finite := by
  refine Set.Finite.subset (s := PrimeSpectrum.zeroLocus (Module.annihilator A M : Set A)) ?_
    fun _ h ↦ Module.annihilator_le_of_mem_support h
  rw [show (Module.annihilator A M : Set A) =
      (RingHom.ker (Ideal.Quotient.mk (Module.annihilator A M)) : Set A) by rw [Ideal.mk_ker],
    ← range_comap_of_surjective _ (Ideal.Quotient.mk (Module.annihilator A M))
      Ideal.Quotient.mk_surjective]
  exact Set.finite_range _

/-- An `A`-module that is finite as a set has finite support in `PrimeSpectrum A`. -/
theorem finite_support_of_finite {M : Type*} [AddCommGroup M] [Module A M]
    [Finite M] : (Module.support A M).Finite :=
  have : IsArtinianRing (A ⧸ Module.annihilator A M) :=
    TauCeti.isArtinianRing_quotient_annihilator
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, isArtinian_of_finite⟩)
  finite_support_of_isArtinianRing_quotient_annihilator

/-- If every cyclic submodule of an `A`-module `M` is Artinian, then every prime ideal in
`Module.support A M` is maximal. -/
theorem isMaximal_of_mem_support_of_isArtinian_span_singleton {M : Type*} [AddCommGroup M]
    [Module A M] (hM : ∀ x : M, IsArtinian A (A ∙ x)) {P : PrimeSpectrum A}
    (hP : P ∈ Module.support A M) :
    P.asIdeal.IsMaximal := by
  obtain ⟨x, hx⟩ := (Module.mem_support_iff_exists_annihilator (R := A) (M := M)).mp hP
  have : IsArtinianRing (A ⧸ (A ∙ x).annihilator) :=
    TauCeti.isArtinianRing_quotient_annihilator_span_singleton (hM x)
  have : IsArtinianRing (A ⧸ P.asIdeal) :=
    (Ideal.Quotient.factor_surjective hx).isArtinianRing
  have : IsDomain (A ⧸ P.asIdeal) := Ideal.Quotient.isDomain P.asIdeal
  exact Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain (A ⧸ P.asIdeal))

end Module

namespace LocalizedModule

variable {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- A fraction `x / s` in `LocalizedModule.AtPrime P M` vanishes if and only if the annihilator
of `x` is not contained in `P`. -/
theorem mk_eq_zero_iff_not_annihilator_le {P : Ideal A} [P.IsPrime] {x : M}
    (s : P.primeCompl) :
    LocalizedModule.mk x s = 0 ↔ ¬ (A ∙ x).annihilator ≤ P := by
  rw [← LocalizedModule.zero_mk (1 : P.primeCompl), LocalizedModule.mk_eq,
    not_le_iff_exists_mem_notMem]
  constructor
  · rintro ⟨⟨r, hrP⟩, hr⟩
    refine ⟨r, (Submodule.mem_annihilator_span_singleton x r).mpr ?_, hrP⟩
    simpa [Submonoid.smul_def] using hr
  · rintro ⟨r, hr, hrP⟩
    exact ⟨⟨r, hrP⟩, by
      simpa [Submonoid.smul_def] using (Submodule.mem_annihilator_span_singleton x r).mp hr⟩

/-- A fraction `(b • x) / s` in `LocalizedModule.AtPrime P M` vanishes if and only if some element
outside `P` multiplies `b` into the annihilator of `x`. -/
theorem mk_smul_eq_zero_iff {P : Ideal A} [P.IsPrime] {b : A} {x : M} (s : P.primeCompl) :
    LocalizedModule.mk (b • x) s = 0 ↔ ∃ t ∉ P, t * b ∈ (A ∙ x).annihilator := by
  rw [mk_eq_zero_iff_not_annihilator_le s, not_le_iff_exists_mem_notMem]
  refine exists_congr fun t ↦ and_comm.trans (and_congr_right fun _ ↦ ?_)
  simp [mul_smul]

end LocalizedModule
