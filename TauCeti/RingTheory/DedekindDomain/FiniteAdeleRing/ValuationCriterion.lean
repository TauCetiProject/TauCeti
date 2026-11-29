/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

/-!
# A local valuation criterion for completed ideals

An integral finite adele belongs to the completed ideal `NÔ` precisely when each of its
components is divisible by every local prime power dividing `N`. This tests adelic
congruences componentwise, without choosing an idele generator for the completed ideal.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

open IsDedekindDomain.HeightOneSpectrum

/-- Membership in a completed ideal is equivalent to the valuation tests at all local prime
powers containing the ideal. For the zero ideal the bounds force every component to vanish. -/
theorem mem_completedIdeal_iff_forall_valued_le {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {N : Ideal R} {x : integralAdeles R K} :
    x ∈ completedIdeal K N ↔ ∀ (v : HeightOneSpectrum R) (k : ℕ), 0 < k → N ≤ v.asIdeal ^ k →
      Valued.v ((x : 𝔸ᶠ[R, K]) v) ≤ WithZero.exp (-(k : ℤ)) := by
  refine ⟨fun hx _ _ _ hk ↦ valued_le_of_mem_completedIdeal hk hx, ?_⟩
  intro hx
  rcases eq_or_ne N ⊥ with rfl | hN
  · rw [completedIdeal_bot, Submodule.mem_bot]
    apply Subtype.ext
    refine FiniteAdeleRing.ext K fun v ↦ ?_
    by_contra hne
    have hy : Valued.v ((x : 𝔸ᶠ[R, K]) v) ≠ 0 := by simpa using hne
    obtain ⟨k, hk⟩ := exists_nat_gt (-WithZero.log (Valued.v ((x : 𝔸ᶠ[R, K]) v)))
    have hb := hx v (k + 1) (Nat.succ_pos _) bot_le
    rw [← WithZero.exp_log hy, WithZero.exp_le_exp] at hb
    omega
  obtain ⟨a, ha⟩ := exists_sub_mem_completedIdeal hN x
  have haN : a ∈ N := by
    rw [← Ideal.iInf_maxPowDividing_eq hN, Submodule.mem_iInf]
    intro v
    rw [HeightOneSpectrum.maxPowDividing]
    set k := (Associates.mk v.asIdeal).count (Associates.mk N).factors
    by_cases hk : k = 0
    · rw [hk, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have hle : N ≤ v.asIdeal ^ k := by
      rw [← Ideal.iInf_maxPowDividing_eq hN]
      exact iInf_le (fun w : HeightOneSpectrum R ↦ w.maxPowDividing N) v
    have hbound := valued_le_of_mem_completedIdeal hle ha
    have ha' : Valued.v ((algebraMap R 𝔸ᶠ[R, K] a) v) ≤ WithZero.exp (-(k : ℤ)) := by
      simpa only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, sub_apply, sub_sub_cancel] using
        (Valuation.map_sub_le _ (hx v k (Nat.pos_of_ne_zero hk) hle) hbound)
    rw [IsScalarTower.algebraMap_apply R K, algebraMap_apply, valuedAdicCompletion_eq_valuation',
      valuation_of_algebraMap, intValuation_le_pow_iff_mem] at ha'
    exact ha'
  simpa only [sub_add_cancel] using add_mem ha (algebraMap_mem_completedIdeal (K := K) haN)

end IsDedekindDomain.FiniteAdeleRing
