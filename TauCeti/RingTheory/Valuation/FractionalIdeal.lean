/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Principal fractional ideals of valuation subrings

The principal fractional ideals of the valuation subring of a field are ordered by the
valuation of their generators, including the zero ideal. This generalizes the previous
local-field formalization `TauCeti.spanSingleton_le_spanSingleton_iff_valuation_le`.
-/

public section

namespace Valuation

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- Inclusion of principal fractional ideals over a valuation subring is the order of the
valuation of the generators. -/
theorem spanSingleton_le_spanSingleton_iff_valuation_le {x y : K} :
    FractionalIdeal.spanSingleton (nonZeroDivisors v.valuationSubring) x ≤
        FractionalIdeal.spanSingleton (nonZeroDivisors v.valuationSubring) y ↔ v x ≤ v y := by
  rw [FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨z, rfl⟩
    rw [Subring.smul_def, smul_eq_mul, map_mul]
    exact mul_le_of_le_one_left' z.property
  · intro h
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp_all⟩
    refine ⟨⟨x / y, ?_⟩, ?_⟩
    · rw [Valuation.mem_valuationSubring_iff, map_div₀]
      exact div_le_one_of_le₀ h zero_le
    · rw [Subring.smul_def, smul_eq_mul, div_mul_cancel₀ x hy]

end Valuation
