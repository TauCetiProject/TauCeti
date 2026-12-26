/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Prime-power congruences on integral finite adeles

The extension of a prime power to the integral adeles imposes just one local congruence,
at the same depth. This expresses the valuation bound of
`IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_pow_iff` in the local integers.
For matrix levels the product version lets us read different depths at different places
without choosing a generating idele.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Membership in the completed power of a prime is detected in the corresponding power
of the maximal ideal of the local integers. -/
theorem mem_completedIdeal_asIdeal_pow_iff {v : HeightOneSpectrum R} {n : ℕ}
    {x : integralAdeles R K} :
    x ∈ completedIdeal K (v.asIdeal ^ n) ↔
      integralProj K v x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n := by
  rw [mem_completedIdeal_pow_iff, v.mem_maximalIdeal_pow_iff, coe_integralProj_apply]

/-- A congruence modulo a product of distinct prime powers in the integral adeles is
equivalent to the individual congruences in the local integers. -/
theorem mem_completedIdeal_prod_asIdeal_pow_iff {S : Finset (HeightOneSpectrum R)}
    {n : HeightOneSpectrum R → ℕ} {x : integralAdeles R K} :
    x ∈ completedIdeal K (∏ v ∈ S, v.asIdeal ^ n v) ↔
      ∀ v ∈ S, integralProj K v x ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v := by
  rw [completedIdeal_prod_eq_iInf K (fun v _ w _ hvw ↦ (v.isCoprime_of_ne w hvw).pow)]
  simp only [Submodule.mem_iInf, mem_completedIdeal_asIdeal_pow_iff]

end IsDedekindDomain.FiniteAdeleRing
