/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Computability.AutomaticSequence.ThueMorse
public import TauCeti.RingTheory.PowerSeries.Cartier
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The Thue–Morse generating series

The generating series `T` of the binary digit sum modulo two has degree exactly two over
`𝔽₂(X)`. It gives a nonrational example of the correspondence between automatic sequences
and algebraic power series. The two Cartier components give the equation
`(1 + X)³ T² + (1 + X)² T + X = 0`. For `Y = (1 + X) T` this becomes the Artin–Schreier
equation `Y² + Y = X / (1 + X)`, whose right side has a simple pole at one.

## References

* G. Christol, T. Kamae, M. Mendès France, G. Rauzy, *Suites algébriques, automates et
  substitutions*, Bull. Soc. Math. France 108 (1980), §2, pp. 402–403.
-/

public section

open PowerSeries
open scoped LaurentSeries RatFunc Polynomial

namespace TauCeti

/-- The generating series `∑ t(n) Xⁿ` of the Thue–Morse sequence over the binary field. -/
noncomputable def thueMorseSeries : (ZMod 2)⟦X⟧ := mk thueMorse

theorem thueMorseSeries_def : thueMorseSeries = mk thueMorse := (rfl)

@[simp]
theorem coeff_thueMorseSeries (n : ℕ) : coeff n thueMorseSeries = thueMorse n := by
  rw [thueMorseSeries_def, coeff_mk]

@[simp]
theorem cartier_two_zero_thueMorseSeries :
    cartier (ZMod 2) 2 0 thueMorseSeries = thueMorseSeries := by
  ext
  simp

@[simp]
theorem cartier_two_one_thueMorseSeries :
    cartier (ZMod 2) 2 1 thueMorseSeries = mk 1 + thueMorseSeries := by
  ext
  simp

/-- The quadratic equation of the Thue–Morse generating series over `𝔽₂[X]`. -/
theorem thueMorseSeries_quadratic :
    (1 + X) ^ 3 * thueMorseSeries ^ 2 + (1 + X) ^ 2 * thueMorseSeries + X = 0 := by
  have : CharP (ZMod 2)⟦X⟧ 2 := charP_of_injective_ringHom C_injective 2
  have h := eq_sum_X_pow_mul_cartier_pow thueMorseSeries
  rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, one_mul, pow_one, cartier_two_zero_thueMorseSeries,
    cartier_two_one_thueMorseSeries, CharTwo.add_sq] at h
  have hg := mk_one_mul_one_sub_eq_one (ZMod 2)
  rw [CharTwo.sub_eq_add] at hg
  rw [CharTwo.add_eq_zero, CharTwo.add_eq_iff_eq_add]
  calc
    _ = (1 + X) ^ 2 * (thueMorseSeries ^ 2 + X * thueMorseSeries ^ 2) := by ring
    _ = (1 + X) ^ 2 * thueMorseSeries - X * (mk 1 * (1 + X)) ^ 2 := by
      conv_rhs => lhs; rhs; rw [h]
      ring
    _ = _ := by rw [hg, one_pow, mul_one, CharTwo.sub_eq_add, add_comm]

private theorem thueMorseSeries_quadratic_laurent :
    let x := algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) RatFunc.X
    let t : LaurentSeries (ZMod 2) := thueMorseSeries
    (1 + x) ^ 3 * t ^ 2 + (1 + x) ^ 2 * t + x = 0 := by
  simpa only [map_add, map_mul, map_pow, map_one, map_zero, RatFunc.coe_X,
    HahnSeries.ofPowerSeries_X] using
    congrArg (HahnSeries.ofPowerSeries ℤ (ZMod 2)) thueMorseSeries_quadratic

open Polynomial in
/-- The Thue–Morse series, viewed as a Laurent series, is not a rational function. -/
theorem thueMorseSeries_notMem_range :
    (thueMorseSeries : (ZMod 2)⸨X⸩) ∉
      (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).range := by
  rintro ⟨r, hr⟩
  let y := (1 + RatFunc.X) * r
  -- A rational solution would express a function with a simple pole as `y² + y`.
  have hy : (1 + RatFunc.X) * (y ^ 2 + y) + RatFunc.X = 0 := by
    apply (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).injective
    simp only [y, map_add, map_mul, map_pow, map_one, map_zero, hr]
    linear_combination thueMorseSeries_quadratic_laurent
  have hpoly : (1 + Polynomial.X) * (y.num ^ 2 + y.num * y.denom) +
      Polynomial.X * y.denom ^ 2 = 0 := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    simp only [map_add, map_mul, map_pow, map_one, map_zero, RatFunc.algebraMap_X]
    have hd := RatFunc.algebraMap_ne_zero y.denom_ne_zero
    rw [← y.num_div_denom] at hy
    field_simp at hy
    linear_combination hy
  -- At one, the equation forces the denominator to vanish. Its derivative then forces
  -- the numerator to vanish too, contradicting coprimality.
  have hd : y.denom.eval 1 = 0 := by
    simpa [CharTwo.add_self_eq_zero] using congrArg (aeval (1 : ZMod 2)) hpoly
  have hn := congrArg (aeval (1 : ZMod 2)) (congrArg Polynomial.derivative hpoly)
  simp [Polynomial.derivative_mul, Polynomial.derivative_sq,
    CharTwo.add_self_eq_zero, hd] at hn
  simpa [hd, hn] using aeval_ne_zero_of_isCoprime y.isCoprime_num_denom (1 : ZMod 2)

open Polynomial in
/-- The degree of the Thue–Morse generating series over `𝔽₂(X)` is exactly two. -/
theorem natDegree_minpoly_thueMorseSeries :
    (minpoly (RatFunc (ZMod 2)) (thueMorseSeries : (ZMod 2)⸨X⸩)).natDegree = 2 := by
  let x := (RatFunc.X : RatFunc (ZMod 2))
  let t : LaurentSeries (ZMod 2) := thueMorseSeries
  let P := Polynomial.C ((1 + x) ^ 3) * Polynomial.X ^ 2 +
    Polynomial.C ((1 + x) ^ 2) * Polynomial.X + Polynomial.C x
  have hx : 1 + x ≠ 0 := by
    simpa [x, add_comm] using RatFunc.algebraMap_ne_zero (X_add_C_ne_zero (1 : ZMod 2))
  have hdeg : P.natDegree = 2 := natDegree_quadratic (pow_ne_zero _ hx)
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt (two_pos.trans_eq hdeg.symm)
  have ht : aeval t P = 0 := by
    simp only [P, map_add, map_mul, map_pow, aeval_C, aeval_X, map_one]
    exact thueMorseSeries_quadratic_laurent
  have halg : IsAlgebraic (RatFunc (ZMod 2)) t := ⟨P, hP, ht⟩
  exact le_antisymm ((natDegree_le_of_dvd (minpoly.dvd _ t ht) hP).trans_eq hdeg)
    ((minpoly.two_le_natDegree_iff halg.isIntegral).mpr thueMorseSeries_notMem_range)

end TauCeti
