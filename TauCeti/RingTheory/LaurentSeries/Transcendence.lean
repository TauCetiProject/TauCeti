/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Laurent series of negative order are transcendental

For a Laurent series of negative order over a commutative ring without zero divisors,
the leading term of a polynomial in the series cannot cancel against the lower powers.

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
  rw [aeval_def] at hF
  have hcmap : algebraMap k (LaurentSeries k) = HahnSeries.C := by
    ext z
    simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
  rw [hcmap] at hF
  rw [hF, HahnSeries.leadingCoeff_zero] at hc
  exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne)
    (pow_ne_zero _ (HahnSeries.leadingCoeff_ne_zero.mpr hJ))) hc.symm

end TauCeti.LaurentSeries
