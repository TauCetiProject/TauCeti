/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.Polynomial.Identities
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Newton steps by exact division

For a polynomial over a commutative ring, `Polynomial.newtonStep` uses
`IsDiscreteValuationRing.quotient` to allow division by a nonunit derivative.
When the derivative divides the value, the step solves the linearized equation.
The resulting Taylor estimate `Polynomial.sub_sq_dvd_eval_sub_mul_sub_newtonStep`
controls the error of the next iterate.
-/

public section

open IsDiscreteValuationRing

namespace Polynomial

variable {A : Type*} [CommRing A] (F : A[X]) {x : A}

/-- One Newton step using `IsDiscreteValuationRing.quotient`. Unlike `Polynomial.newtonMap`,
this can divide by a nonunit. It fixes `x` if the derivative vanishes or does not divide
the value. Otherwise it subtracts a quotient, which is unique if the derivative
is regular. -/
noncomputable def newtonStep (x : A) : A := x - quotient (F.eval x) (F.derivative.eval x)

/-- A Newton step subtracts the quotient of the value by the derivative. -/
theorem newtonStep_apply (x : A) :
    F.newtonStep x = x - quotient (F.eval x) (F.derivative.eval x) := (rfl)

/-- A Newton step fixes a point where the derivative vanishes. -/
@[simp] theorem newtonStep_apply_of_derivative_eval_eq_zero (h : F.derivative.eval x = 0) :
    F.newtonStep x = x := by simp [newtonStep_apply, quotient, h]

/-- A Newton step fixes a point where the derivative does not divide the value. -/
@[simp] theorem newtonStep_apply_of_not_dvd (h : ¬ F.derivative.eval x ∣ F.eval x) :
    F.newtonStep x = x := by simp [newtonStep_apply, quotient, h]

/-- If the derivative divides the value, the Newton step solves the linearized equation. -/
theorem eval_eq_derivative_eval_mul_sub_newtonStep (h : F.derivative.eval x ∣ F.eval x) :
    F.eval x = F.derivative.eval x * (x - F.newtonStep x) := by
  simpa only [newtonStep_apply, sub_sub_cancel] using h.eq_mul_quotient

/-- A regular derivative determines the exact correction when it divides the value. -/
theorem newtonStep_eq_sub_of_eval_eq_mul (hd : IsLeftRegular (F.derivative.eval x))
    {c : A} (h : F.eval x = F.derivative.eval x * c) : F.newtonStep x = x - c := by
  have he := F.eval_eq_derivative_eval_mul_sub_newtonStep (x := x) ⟨c, h⟩
  rw [hd (h.symm.trans he), sub_sub_cancel]

/-- A Newton step fixes every root over a ring without zero divisors. -/
@[simp] theorem newtonStep_apply_of_eval_eq_zero [NoZeroDivisors A] (h : F.eval x = 0) :
    F.newtonStep x = x := by
  by_cases hd : F.derivative.eval x = 0
  · exact F.newtonStep_apply_of_derivative_eval_eq_zero hd
  rw [F.newtonStep_eq_sub_of_eval_eq_mul (IsRegular.of_ne_zero hd).left (c := 0)
    (by rwa [mul_zero]), sub_zero]

/-- Over a ring without zero divisors, if the derivative divides the value at `x`, then
the Newton step fixes `x` exactly when `x` is a root. -/
@[simp] theorem newtonStep_eq_self_iff [NoZeroDivisors A] (h : F.derivative.eval x ∣ F.eval x) :
    F.newtonStep x = x ↔ F.eval x = 0 := by
  refine ⟨fun hx ↦ ?_, F.newtonStep_apply_of_eval_eq_zero⟩
  simpa only [hx, sub_self, mul_zero] using F.eval_eq_derivative_eval_mul_sub_newtonStep h

/-- For an exact Newton step, the linearization at `x` agrees with `F` modulo `(z - x) ^ 2`. -/
theorem sub_sq_dvd_eval_sub_mul_sub_newtonStep (h : F.derivative.eval x ∣ F.eval x) (z : A) :
    (z - x) ^ 2 ∣ F.eval z - F.derivative.eval x * (z - F.newtonStep x) := by
  rw [← sub_add_sub_cancel z x (F.newtonStep x), mul_add,
    ← F.eval_eq_derivative_eval_mul_sub_newtonStep h, sq, add_comm, ← sub_sub]
  exact F.mul_dvd_eval_sub_eval_sub_mul (by simp) dvd_rfl dvd_rfl

end Polynomial
