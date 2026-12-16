/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The substitution inverse ignores the constant coefficient

Mathlib constructs the compositional inverse `PowerSeries.substInvOfIsUnit P` of a series
`P = u X + ⋯` whose linear coefficient `u` is a unit, by a recursion on the coefficients of the
inverse. The construction makes sense for every `P` with a unit linear coefficient, and only reads
the coefficients of `P` of positive degree: the recursion compares coefficients of positive degree
of `P` substituted into a series with zero constant coefficient, and a constant summand of `P` only
changes the constant coefficient of that substitution.

## Main results

* `PowerSeries.substInvOfIsUnit_add_C`: adding a constant `c` to `P` does not change
  `P.substInvOfIsUnit`.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The coefficients of the explicit construction `substInvFun` do not depend on the constant
coefficient of the input series. -/
private theorem substInvFun_add_C (P : R⟦X⟧) (c : R)
    [Invertible (coeff 1 P)] [Invertible (coeff 1 (P + C c))] (n : ℕ) :
    substInvFun (P + C c) n = substInvFun P n := by
  have hinv : ⅟(coeff 1 (P + C c)) = ⅟(coeff 1 P) :=
    invOf_eq_right_inv (by simp)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [substInvFun]
    | 1, _ => simp [substInvFun]
    | m + 2, ih =>
      have hS : HasSubst (∑ i : Fin (m + 2), C (substInvFun P i.val) * X ^ i.val) := by
        refine .of_constantCoeff_zero' ?_
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_sum_C_mul_X_pow]
        simp [substInvFun]
      have hSc : ∑ i : Fin (m + 2), C (substInvFun (P + C c) i.val) * X ^ i.val =
          ∑ i : Fin (m + 2), C (substInvFun P i.val) * X ^ i.val :=
        Finset.sum_congr rfl fun i _ ↦ by rw [ih i (by omega)]
      rw [substInvFun, substInvFun, hinv, hSc, subst_add hS, subst_C, ← C_apply, map_add, coeff_C]
      · simp
      all_goals omega

/-- The explicit construction `substInvOfIsUnit` ignores the constant coefficient of the input
series: adding a constant `c` to `P` does not change it. -/
@[simp]
theorem substInvOfIsUnit_add_C (P : R⟦X⟧) (c : R) (h : IsUnit (coeff 1 (P + C c))) :
    (P + C c).substInvOfIsUnit h = P.substInvOfIsUnit (by simpa [coeff_C] using h) := by
  have hP : IsUnit (coeff 1 P) := by simpa [coeff_C] using h
  let := h.invertible
  let := hP.invertible
  ext n
  simp only [substInvOfIsUnit, substInv, coeff_mk]
  exact substInvFun_add_C P c n

end PowerSeries
