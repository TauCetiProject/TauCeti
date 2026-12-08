/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

/-!
# Integral finite adeles supported away from an ideal

Let `R` be a Dedekind domain with fraction field `K`, `Ô` its integral finite adeles and `N` an
ideal of `R`. An integral finite adele whose components vanish outside a finite set `S` of places,
none of which contains `N`, lies in the completed ideal `NÔ`
(`IsDedekindDomain.FiniteAdeleRing.completedIdeal`): by prime avoidance some `r ∈ N` lies in none
of the places of `S`, so `r` is a unit at every place of `S`, and `x = r · (x / r)` with `x / r`
integral.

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
  obtain ⟨r, hrN, hrS⟩ : ∃ r ∈ N, ∀ v ∈ S, r ∉ v.asIdeal := by
    by_contra! h
    obtain ⟨v, hv, hle⟩ := (Ideal.subset_union_prime (f := fun v : HeightOneSpectrum R ↦
      v.asIdeal) v₀ v₀ fun v _ _ _ ↦ v.isPrime).1 fun r hr ↦ by
        obtain ⟨v, hv, hrv⟩ := h r hr
        exact Set.mem_biUnion hv hrv
    exact hS v hv hle
  set c : K := algebraMap R K r
  have hc : c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2
    fun h ↦ hrS v₀ hv₀ (h ▸ v₀.asIdeal.zero_mem)
  -- `x / r` is integral: it vanishes off `S`, and `r` is a unit at the places of `S`
  have hy : (x : 𝔸ᶠ[R, K]) * algebraMap K 𝔸ᶠ[R, K] c⁻¹ ∈ integralAdeles R K := by
    rw [mem_integralAdeles]
    intro v
    by_cases hv : v ∈ S
    · rw [mem_adicCompletionIntegers, mul_apply, Valuation.map_mul, algebraMap_apply,
        valuedAdicCompletion_eq_valuation', map_inv₀, valuation_of_algebraMap,
        intValuation_eq_one_iff.2 (hrS v hv), inv_one, mul_one]
      exact (mem_adicCompletionIntegers R K v).mp (mem_integralAdeles.mp x.property v)
    · rw [mul_apply, hx v hv, zero_mul]
      exact zero_mem _
  have hxr : x = algebraMap R (integralAdeles R K) r * ⟨_, hy⟩ := by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply R K,
      mul_left_comm, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one]
  rw [hxr]
  exact Ideal.mul_mem_right _ _ (algebraMap_mem_completedIdeal hrN)

end IsDedekindDomain.FiniteAdeleRing
