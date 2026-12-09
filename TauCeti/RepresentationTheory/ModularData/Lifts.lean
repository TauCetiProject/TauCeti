/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.RepresentationTheory.ModularData.Basic

/-!
# Powers of scalar lifts of numerical twists

The unit twist determines the scalar factor in every common power.
This is the numerical prerequisite for the exact lifted-order reduction.
-/

public section

namespace NumericalModularData

variable {r : ℕ} [NeZero r]

/-- A power of a scalar lift is trivial exactly when both factors have trivial power. -/
theorem scalar_twist_power_iff (a : NumericalInput r) (h0 : a.twists 0 = 1)
    (β : ℂ) (k : ℕ) :
    (∀ i, (β * a.twists i) ^ k = 1) ↔ β ^ k = 1 ∧ ∀ i, a.twists i ^ k = 1 := by
  constructor
  · intro h
    have hβ : β ^ k = 1 := by
      simpa only [h0, mul_one] using h 0
    refine ⟨hβ, fun i ↦ ?_⟩
    simpa only [mul_pow, hβ, one_mul] using h i
  · rintro ⟨hβ, ht⟩ i
    rw [mul_pow, hβ, ht i, one_mul]

end NumericalModularData
