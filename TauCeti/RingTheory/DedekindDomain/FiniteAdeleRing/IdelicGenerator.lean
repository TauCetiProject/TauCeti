/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal

/-!
# Idelic generators of integral ideals

Let `R` be a Dedekind domain with fraction field `K` and `Ô = ∏_v 𝒪_v` its integral finite adeles.
A nonzero ideal `N` of `R` becomes principal in `Ô`: it is defined by an integral finite idele `t`
that is `1` at the places not dividing `N` and whose order at every place `v` is the multiplicity
of `v` in `N`. Then `NÔ = tÔ` is the kernel of the reduction `Ô → R ⧸ N`, and for a finite adele
`y` we have `c y ∈ Ô` for all `c ∈ N` exactly when `t y ∈ Ô`. The general facts used here are
`IsDedekindDomain.FiniteAdeleRing.exists_toFractionalIdeal_eq_and_apply_eq_one`,
`IsDedekindDomain.FiniteAdeleRing.completedIdeal_toIntegralIdeal`,
`IsDedekindDomain.FiniteAdeleRing.forall_algebraMap_mul_mem_integralAdeles_iff` and
`IsDedekindDomain.FiniteAdeleRing.ker_integralAdelesToQuotient`.

## Main declarations

* `IsDedekindDomain.FiniteAdeleRing.exists_toIntegralIdeal_eq_and_apply_eq_one`: a nonzero
  integral ideal is defined by an integral finite idele that is `1` at the places not dividing it.
* `IsDedekindDomain.FiniteAdeleRing.exists_idelicGenerator`: the idelic generator of `N`, with
  all of the above properties.

## References

* Ported from `New.exists_idele_v_eq_exp_neg_multiplicity` and
  `New.exists_reduction_and_idele_generator` in `src/Lib/Adelic/Adeles/LocalFactors.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), restated for a general Dedekind domain on
  `toIntegralIdeal`, `completedIdeal` and `quotientEquivQuotientCompletedIdeal`.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped nonZeroDivisors

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Every nonzero integral ideal `N` is defined by an integral finite idele `t` with `t_v = 1` at
the places `v` not dividing `N`. -/
theorem exists_toIntegralIdeal_eq_and_apply_eq_one (N : (Ideal R)⁰) :
    ∃ t : integralFiniteIdeles R K, toIntegralIdeal t = N ∧
      ∀ v : HeightOneSpectrum R, ¬(N : Ideal R) ≤ v.asIdeal →
        ((t : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) v = 1 := by
  obtain ⟨t, ht, ht1⟩ := exists_toFractionalIdeal_eq_and_apply_eq_one (FractionalIdeal.mk0 K N)
  have hint : t ∈ integralFiniteIdeles R K := mem_integralFiniteIdeles.mpr
    (coe_mem_integralAdeles_of_toFractionalIdeal_eq (nonZeroDivisors.coe_ne_zero N) ht)
  refine ⟨⟨t, hint⟩, Subtype.ext (FractionalIdeal.coeIdeal_injective (K := K) ?_), fun v hv ↦ ?_⟩
  · dsimp only
    rw [coe_toIntegralIdeal, ht, FractionalIdeal.coe_mk0]
  · refine ht1 v ?_
    rw [FractionalIdeal.coe_mk0]
    exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.coe_ne_zero N)).mpr
      (by rwa [Ideal.dvd_iff_le])

/-- **Idelic generators of ideals.** A nonzero ideal `N` of `R` is defined by an integral finite
idele `t` such that: `t_v = 1` at the places `v` not dividing `N`; the order of `t` at every place
`v` is the multiplicity of `v` in `N`; `NÔ = tÔ` is the kernel of the reduction `Ô → R ⧸ N`; and
for a finite adele `y`, `c y ∈ Ô` for all `c ∈ N` exactly when `t y ∈ Ô`. -/
theorem exists_idelicGenerator {N : Ideal R} (hN : N ≠ ⊥) :
    ∃ t : integralFiniteIdeles R K,
      (toIntegralIdeal t : Ideal R) = N ∧
      (∀ v : HeightOneSpectrum R, ¬N ≤ v.asIdeal → ((t : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) v = 1) ∧
      (∀ v : HeightOneSpectrum R,
        adicOrd (t : 𝔸ᶠ[R, K]ˣ) v = FractionalIdeal.count K v (N : FractionalIdeal R⁰ K)) ∧
      RingHom.ker (integralAdelesToQuotient K hN) =
        Ideal.span {(⟨(t : 𝔸ᶠ[R, K]ˣ), mem_integralFiniteIdeles.mp t.property⟩ :
          integralAdeles R K)} ∧
      ∀ y : 𝔸ᶠ[R, K], (∀ c ∈ N, algebraMap R 𝔸ᶠ[R, K] c * y ∈ integralAdeles R K) ↔
        ((t : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) * y ∈ integralAdeles R K := by
  obtain ⟨t, ht, ht1⟩ :=
    exists_toIntegralIdeal_eq_and_apply_eq_one (K := K) ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩
  have htN : (toIntegralIdeal t : Ideal R) = N := congrArg Subtype.val ht
  refine ⟨t, htN, ht1, fun v ↦ ?_, ?_, fun y ↦ ?_⟩
  · rw [← count_coe_toFractionalIdeal, ← coe_toIntegralIdeal, htN]
  · rw [ker_integralAdelesToQuotient, ← completedIdeal_toIntegralIdeal, htN]
  · rw [← forall_algebraMap_mul_mem_integralAdeles_iff, htN]

end IsDedekindDomain.FiniteAdeleRing
