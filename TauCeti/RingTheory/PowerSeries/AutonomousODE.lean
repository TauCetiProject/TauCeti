/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.FormalODE
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Autonomous differential equations for formal power series

For an autonomous equation `y' = g(y)` with `y(0) = 0`, each successive coefficient of `y`
is determined by the lower ones. Over a `ℚ`-algebra the recurrence also gives existence,
without requiring the constant coefficient of `g` to be a unit.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- Over an additively torsion-free ring, two zero-constant solutions of `y' = h(y)` agree. -/
theorem eq_of_derivative_eq_subst [HasUniqueDiv R] {f g h : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hdf : derivative f = h.subst f) (hdg : derivative g = h.subst g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp only [coeff_zero_eq_constantCoeff_apply, hf, hg]
    have he : X ^ (n + 1) ∣ f - g := X_pow_dvd_iff.mpr fun k hk ↦ by
      rw [map_sub, ih k hk, sub_self]
    have hz := X_pow_dvd_iff.mp (X_pow_dvd_subst_sub_subst hf he h) n n.lt_succ_self
    rw [map_sub, ← hdf, ← hdg, sub_eq_zero, coeff_derivative, coeff_derivative] at hz
    apply nsmul_right_injective (Nat.succ_ne_zero n)
    simpa only [nsmul_eq_mul, Nat.cast_succ, mul_comm ((n : R) + 1)] using hz

/-- The autonomous differential equation `y' = g(y)` has a unique formal solution
with `y(0) = 0` over a commutative `ℚ`-algebra. -/
theorem existsUnique_zero_constant_derivative_eq_subst [Algebra ℚ R] (g : R⟦X⟧) :
    ∃! y : R⟦X⟧, constantCoeff y = 0 ∧ derivative y = g.subst y := by
  refine existsUnique_derivative_eq_of_trunc_eq (g.subst ·) 0 fun y z hy _ m h => ?_
  rw [trunc_eq_trunc_iff_le_order_sub, nat_le_order_iff, ← X_pow_dvd_iff] at h ⊢
  exact X_pow_dvd_subst_sub_subst hy h g

end PowerSeries
