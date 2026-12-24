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
at the same depth. This extends the residue test of
`IsDedekindDomain.HeightOneSpectrum.residue_integralProj_eq_zero_iff` to arbitrary depths.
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
  have forward {y : integralAdeles R K} (hy : y ∈ completedIdeal K (v.asIdeal ^ n)) :
      integralProj K v y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n := by
    rw [v.mem_maximalIdeal_pow_iff, coe_integralProj_apply]
    exact valued_le_of_mem_completedIdeal le_rfl hy
  refine ⟨forward, fun hx ↦ ?_⟩
  -- Approximate by a diagonal integer, for which the local condition contracts to v^n.
  have hn : v.asIdeal ^ n ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact pow_ne_zero _ (Ideal.zero_eq_bot (R := R) ▸ v.ne_bot)
  obtain ⟨a, ha⟩ := exists_sub_mem_completedIdeal hn x
  have h := forward ha
  rw [map_sub, integralProj_algebraMap] at h
  have ha' : a ∈ v.asIdeal ^ n := by
    rw [← v.under_maximalIdeal_pow_adicCompletionIntegers (K := K) n, Ideal.under_def,
      Ideal.mem_comap]
    simpa using sub_mem hx h
  simpa using add_mem ha (algebraMap_mem_completedIdeal (K := K) ha')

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
