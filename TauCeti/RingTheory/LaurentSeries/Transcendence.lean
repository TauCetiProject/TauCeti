/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Laurent series of nonzero order are transcendental

For a Laurent series of negative order over a commutative ring without zero divisors,
the leading term of a polynomial in the series cannot cancel against the lower powers.
For a series of positive order, which is a power series without constant term, a nonzero
polynomial in the series factors as a power of the series times a polynomial with nonzero
constant term, and the second factor keeps that constant term. So every Laurent series of
nonzero order is transcendental over the coefficients.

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

/-- A Laurent series of nonzero order is transcendental over a coefficient ring without zero
divisors. -/
theorem transcendental_of_order_ne_zero {k : Type*} [CommRing k] [NoZeroDivisors k]
    {J : LaurentSeries k} (h : J.order ≠ 0) : Transcendental k J := by
  have hJ : J ≠ 0 := fun he ↦ h (by simp [he])
  rcases h.lt_or_gt with hneg | hpos
  · exact transcendental_of_orderTop_lt_zero <| by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hJ]
      exact_mod_cast hneg
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
    set Q : PowerSeries k := PowerSeries.X ^ n * J.powerSeriesPart
    have hQ : HahnSeries.ofPowerSeries ℤ k Q = J :=
      LaurentSeries.X_order_mul_powerSeriesPart hn.symm
    have hQ0 : PowerSeries.constantCoeff Q = 0 := by
      have : n ≠ 0 := by rintro rfl; simp_all
      simp [Q, zero_pow this]
    have hcomp : (HahnSeries.ofPowerSeries ℤ k).comp (algebraMap k (PowerSeries k)) =
        algebraMap k (LaurentSeries k) := rfl
    refine transcendental_iff.mpr fun F hF ↦ by_contra fun hF0 ↦ ?_
    obtain ⟨q, hFq, hq⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hF0 0
    rw [map_zero, sub_zero] at hFq
    rw [map_zero, sub_zero, X_dvd_iff] at hq
    rw [hFq, map_mul, map_pow, aeval_X, mul_eq_zero_iff_left (pow_ne_zero _ hJ), ← hQ,
      aeval_def, ← hcomp, ← hom_eval₂, ← aeval_def,
      map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] at hF
    apply hq
    simpa [aeval_def, hom_eval₂, hQ0, eval₂_at_zero] using congrArg PowerSeries.constantCoeff hF

end TauCeti.LaurentSeries
