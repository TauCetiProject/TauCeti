/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Products of geometric series in separate variables

The coefficient of `X^t` in the product of the geometric series with ratios `a i * X i`
is the monomial evaluated at `a`. Using `invOfUnit` allows the coefficients themselves to
be functions or restricted power series over any commutative ring.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- The generating series of all monomials evaluated at `a`, in coefficient form. -/
@[simp]
theorem coeff_prod_invOfUnit_one_sub_C_mul_X (a : σ → R) (t : σ →₀ ℕ) :
    coeff t (∏ i, invOfUnit (1 - C (a i) * X i) 1) = ∏ i, a i ^ t i := by
  have hinv (i : σ) : invOfUnit (1 - C (a i) * X i) 1 =
      (PowerSeries.mk fun n => a i ^ n).toMvPowerSeries i := by
    symm
    refine left_inv_eq_right_inv ?_ (mul_invOfUnit _ _ (by simp))
    simpa only [map_mul, map_sub, map_one, PowerSeries.toMvPowerSeries_C,
      PowerSeries.toMvPowerSeries_X] using
      congrArg (PowerSeries.toMvPowerSeries i)
        (powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (a i))
  simp only [hinv, PowerSeries.coeff_prod_toMvPowerSeries, PowerSeries.coeff_mk]

end TauCeti.MvPowerSeries
