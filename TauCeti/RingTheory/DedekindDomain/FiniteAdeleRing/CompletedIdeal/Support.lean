/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.Ideal.PrimeAvoidance

/-!
# Integral finite adeles supported away from an ideal

Let `R` be a Dedekind domain with fraction field `K`, `Ô` its integral finite adeles and `N` an
ideal of `R`. An integral finite adele whose components vanish outside a finite set `S` of places,
none of which contains `N`, lies in the completed ideal `NÔ`
(`IsDedekindDomain.FiniteAdeleRing.completedIdeal`): by prime avoidance
(`Ideal.exists_mem_forall_add_notMem`) some `r ∈ N` lies in none of the places of `S`, so `r` is
a unit at every place of `S`, and `x = r · (x / r)` with `x / r` integral.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_of_forall_notMem_eq_zero`.
-/

public section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Integral adeles supported away from `N` lie in `NÔ`.** If the components of an integral
finite adele `x` vanish outside a finite set `S` of places, none of which contains the ideal `N`,
then `x ∈ NÔ`. -/
theorem mem_completedIdeal_of_forall_notMem_eq_zero {N : Ideal R}
    {S : Finset (HeightOneSpectrum R)} (hS : ∀ v ∈ S, ¬ N ≤ v.asIdeal) {x : integralAdeles R K}
    (hx : ∀ v ∉ S, (x : 𝔸ᶠ[R, K]) v = 0) : x ∈ completedIdeal K N := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · -- for `S = ∅` the adele `x` is `0`
    have hx₀ : x = 0 := Subtype.ext <| FiniteAdeleRing.ext K fun v ↦ hx v (Finset.notMem_empty v)
    exact hx₀ ▸ zero_mem _
  -- prime avoidance: some `r ∈ N` lies in no place of `S`
  obtain ⟨r, hrN, hrS⟩ := Ideal.exists_mem_forall_add_notMem (a := 0) (I := N)
    (S.finite_toSet.image fun v ↦ v.asIdeal) (by rintro _ ⟨v, -, rfl⟩; exact v.isPrime)
    (by rintro _ ⟨v, hv, rfl⟩ -; exact hS v hv)
  simp only [zero_add, Set.forall_mem_image, Finset.mem_coe] at hrS
  have hc : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2
    fun h ↦ hrS hv₀ (h ▸ v₀.asIdeal.zero_mem)
  -- `x / r` is integral: it vanishes off `S`, and `r` is a unit at the places of `S`
  have hy : (x : 𝔸ᶠ[R, K]) * algebraMap K 𝔸ᶠ[R, K] (algebraMap R K r)⁻¹ ∈ integralAdeles R K := by
    rw [mem_integralAdeles]
    intro v
    by_cases hv : v ∈ S
    · simpa [mem_adicCompletionIntegers, valuedAdicCompletion_eq_valuation',
        valuation_of_algebraMap, intValuation_eq_one_iff.2 (hrS hv)] using
        (mem_adicCompletionIntegers R K v).mp (mem_integralAdeles.mp x.property v)
    · simp [hx v hv]
  have hxr : x = algebraMap R (integralAdeles R K) r * ⟨_, hy⟩ := Subtype.ext <| by
    simp [IsScalarTower.algebraMap_apply R K 𝔸ᶠ[R, K], mul_left_comm _ (x : 𝔸ᶠ[R, K]), ← map_mul,
      hc]
  rw [hxr]
  exact Ideal.mul_mem_right _ _ (algebraMap_mem_completedIdeal hrN)

end IsDedekindDomain.FiniteAdeleRing
