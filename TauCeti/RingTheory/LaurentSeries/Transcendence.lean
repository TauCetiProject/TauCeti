/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.HahnSeries.Inverse

/-!
# Laurent series of nonzero order are transcendental

For a Laurent series of negative order over a commutative ring without zero divisors,
the leading term of a polynomial in the series cannot cancel against the lower powers.
Over a field, a series of positive order has an inverse of negative order, so every Laurent
series of nonzero order is transcendental over the coefficient field.

## Provenance

Xiangmiao Yin proved injectivity for a Laurent series whose leading coefficient is one in
[Cox.polynomial_eval₂_laurentSeries_injective](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/LaurentPolynomialEvaluation.lean#L178-L188).
Here the leading coefficient formula removes that normalization.
-/

public section

open Polynomial

namespace TauCeti.LaurentSeries

/-- A Laurent series with a pole is transcendental over a coefficient ring without zero divisors. -/
theorem transcendental_of_orderTop_lt_zero {k : Type*} [CommRing k] [NoZeroDivisors k]
    {J : LaurentSeries k} (h : J.orderTop < 0) : Transcendental k J := by
  have hJ : J ≠ 0 := fun he ↦ by simp [he] at h
  have : Nontrivial k := by
    rcases subsingleton_or_nontrivial k with _ | hk
    · exact (hJ (Subsingleton.elim _ _)).elim
    · exact hk
  have : IsDomain k := NoZeroDivisors.to_isDomain k
  refine transcendental_iff.mpr fun F hF ↦ ?_
  by_contra hne
  have hc := LaurentSeries.leadingCoeff_eval₂_C h F
  rw [aeval_def, algebraMap_eq_C_comp, Algebra.algebraMap_self, RingHom.comp_id] at hF
  rw [hF, HahnSeries.leadingCoeff_zero] at hc
  exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne)
    (pow_ne_zero _ (HahnSeries.leadingCoeff_ne_zero.mpr hJ))) hc.symm

/-- A Laurent series of nonzero order is transcendental over its coefficient field. -/
theorem transcendental_of_order_ne_zero {K : Type*} [Field K] {J : LaurentSeries K}
    (h : J.order ≠ 0) : Transcendental K J := by
  have hJ : J ≠ 0 := fun he ↦ h (by simp [he])
  rcases h.lt_or_gt with hneg | hpos
  · exact transcendental_of_orderTop_lt_zero <| by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hJ]
      exact_mod_cast hneg
  · refine fun halg ↦ transcendental_of_orderTop_lt_zero (k := K) (J := J⁻¹) ?_ halg.inv
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hJ), HahnSeries.order_inv]
    exact_mod_cast neg_neg_of_pos hpos

end TauCeti.LaurentSeries
