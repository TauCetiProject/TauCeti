/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.RepresentationTheory.ModularData.Basic
public import TauCeti.GroupTheory.OrderOfElement.Pi

/-!
# Powers and orders of normalized numerical twists

When the conventional unit twist is one, generic commutative-monoid scalar-multiplication
lemmas give the common-power criterion and exact order of lifted numerical twists.
-/

public section

namespace TauCeti.NumericalModularData.NumericalInput

variable {r : ℕ} [NeZero r]

/-- When the unit twist is one, a lifted power is trivial exactly when both factors are. -/
theorem scalar_twist_power_iff (a : NumericalInput r) (h0 : a.twists 0 = 1)
    (β : ℂ) (k : ℕ) :
    (∀ i, (β * a.twists i) ^ k = 1) ↔ β ^ k = 1 ∧ ∀ i, a.twists i ^ k = 1 :=
  Pi.pow_const_mul_eq_one_iff a.twists h0 β k

/-- When the unit twist is one, the lifted order is the least common multiple of the orders. -/
theorem orderOf_scalar_twists (a : NumericalInput r) (h0 : a.twists 0 = 1)
    (β : ℂ) :
    orderOf (fun i ↦ β * a.twists i) = Nat.lcm (orderOf β) (orderOf a.twists) :=
  Pi.orderOf_const_mul a.twists h0 β

end TauCeti.NumericalModularData.NumericalInput
