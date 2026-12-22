/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
import TauCeti.RingTheory.Valuation.FractionalIdeal

/-!
# Fractional ideals of a discrete valuation ring

Membership in any integer power of the maximal ideal, including negative powers, is
characterized by a lower bound on the integer-normalized additive valuation.
-/

public section

open scoped nonZeroDivisors
open IsLocalRing FractionalIdeal

namespace Valuation

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) [v.IsRankOneDiscrete]

/-- Membership in a fractional power of the maximal ideal is equivalent to a lower bound
on the integer-normalized additive valuation, with zero allowed. -/
theorem mem_maximalIdeal_zpow_iff_le_normalizedRealAddVal {x : K} {n : ℤ} :
    x ∈ (maximalIdeal v.valuationSubring : FractionalIdeal v.valuationSubring⁰ K) ^ n ↔
      ((n : ℝ) : WithTop ℝ) ≤ v.normalizedRealAddVal x := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v
  have hP : (maximalIdeal v.valuationSubring : FractionalIdeal v.valuationSubring⁰ K) ^ n =
      spanSingleton v.valuationSubring⁰ ((π : K) ^ n) := by
    rw [hπ.is_generator, coeIdeal_span_singleton, ValuationSubring.algebraMap_apply,
      map_zpow₀]
  have hpow : v.normalizedRealAddVal ((π : K) ^ n) = ((n : ℝ) : WithTop ℝ) :=
    v.normalizedRealAddVal_eq_intCast_iff.mpr (by rw [map_zpow₀, hπ.val])
  rw [hP, ← hpow, v.normalizedRealAddVal_le_normalizedRealAddVal_iff,
    ← FractionalIdeal.spanSingleton_le_iff_mem, v.spanSingleton_le_spanSingleton_iff_valuation_le]

end Valuation
