/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.RepresentationTheory.ModularData.Basic
public import Mathlib.GroupTheory.OrderOfElement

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

/-- The order of a scalar lift is the least common multiple of the two orders. -/
theorem orderOf_scalar_twists (a : NumericalInput r) (h0 : a.twists 0 = 1)
    (β : ℂ) :
    orderOf (fun i ↦ β * a.twists i) = Nat.lcm (orderOf β) (orderOf a.twists) := by
  have hp (k : ℕ) :
      (fun i ↦ β * a.twists i) ^ k = 1 ↔ β ^ k = 1 ∧ a.twists ^ k = 1 := by
    constructor
    · intro h
      obtain ⟨hβ, ht⟩ := (scalar_twist_power_iff a h0 β k).mp (fun i ↦ congrFun h i)
      exact ⟨hβ, funext ht⟩
    · rintro ⟨hβ, ht⟩
      exact funext ((scalar_twist_power_iff a h0 β k).mpr ⟨hβ, fun i ↦ congrFun ht i⟩)
  have hd (k : ℕ) :
      orderOf (fun i ↦ β * a.twists i) ∣ k ↔
        orderOf β ∣ k ∧ orderOf a.twists ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one,
      orderOf_dvd_iff_pow_eq_one]
    exact hp k
  apply Nat.dvd_antisymm
  · exact (hd _).mpr ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  · obtain ⟨hβ, ht⟩ := (hd _).mp (dvd_refl (orderOf (fun i ↦ β * a.twists i)))
    exact Nat.lcm_dvd hβ ht

end NumericalModularData
