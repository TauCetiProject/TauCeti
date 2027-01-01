/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.PowerSeries.Rational
import TauCeti.RingTheory.LaurentSeries.RatFunc

/-!
# The value of a rational power series as a rational function

Let `K` be a field. A power series `f` over `K` is rational if and only if its image in the field
`K⸨X⸩` of Laurent series is the Laurent expansion at `0` of a rational function. This rational
function is unique, since `K(X)` embeds into `K⸨X⸩`; it is the *value* of `f`. If `f * Q = P` for
polynomials `P` and `Q ≠ 0`, the value of `f` is `P / Q`.

An operation on `K(X)` that does not extend to power series, such as the substitution
`X ↦ 1 / X`, can be applied to the value of a rational series.

Taking values is injective and compatible with the ring operations. Consequently the quotient of two
rational series is rational whenever it is a power series.

## Main definitions

* `PowerSeries.IsRational.ratFunc`: the value of a rational power series, a rational function.

## Main results

* `PowerSeries.isRational_iff_exists_coe_eq`: a power series is rational if and only if it is the
  Laurent expansion at `0` of a rational function.
* `PowerSeries.IsRational.coe_ratFunc`, `PowerSeries.IsRational.ratFunc_eq_iff`: the value of `f` is
  the unique rational function with Laurent expansion `f`.
* `PowerSeries.IsRational.ratFunc_eq_div_iff`: for `Q ≠ 0`, the value of `f` is `P / Q` if and
  only if `f * Q = P`.
* `PowerSeries.IsRational.ratFunc_eq_C_mul_X_zpow_mul_iff`: the values of `f` and `g` agree up to
  a scalar `c` and a power `X ^ (r - s)` if and only if `X ^ s * f = c X ^ r * g`.
* `PowerSeries.IsRational.of_mul`, `PowerSeries.IsRational.ratFunc_eq_div_of_mul`: if `g ≠ 0` and
  `g * h` are rational, then `h` is rational, and its value is the quotient of their values.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, §4.2, the discussion before Proposition 4.2.5 (exact quotients of rational series).
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the statement of
  `PowerSeries.isRational_iff_exists_coe_eq` is adapted from
  `isRationalSeries_iff_exists_isExpansion` in
  `EnumerativeCombinatorics/RationalSeries/Basic.lean`, and that of `PowerSeries.IsRational.of_mul`
  from `IsRationalSeries.of_eq_mul` in `EnumerativeCombinatorics/RationalSeries/Hadamard.lean`.
-/

public section

noncomputable section

open Polynomial
open scoped LaurentSeries RatFunc

namespace PowerSeries

variable {K : Type*} [Field K] {f g : K⟦X⟧}

/-- A power series over a field is rational if and only if it is the Laurent expansion at `0` of a
rational function. -/
theorem isRational_iff_exists_coe_eq :
    IsRational f ↔ ∃ r : RatFunc K, (r : K⸨X⸩) = (f : K⸨X⸩) := by
  rw [isRational_iff_exists_ne_zero]
  refine ⟨fun ⟨P, Q, hQ, h⟩ ↦ ⟨_, ((RatFunc.coe_eq_coe_div_iff hQ).2 (by rwa [mul_comm])).symm⟩,
    fun ⟨r, hr⟩ ↦ ⟨r.num, r.denom, r.denom_ne_zero, ?_⟩⟩
  rw [mul_comm, ← RatFunc.coe_eq_coe_iff_denom_mul_eq_num, hr]

namespace IsRational

/-- The value of a rational power series over a field: the unique rational function whose Laurent
expansion at `0` is the series. -/
def ratFunc (hf : IsRational f) : RatFunc K :=
  (isRational_iff_exists_coe_eq.1 hf).choose

/-- The Laurent expansion at `0` of the value of a rational series is the series. -/
@[simp]
theorem coe_ratFunc (hf : IsRational f) : (hf.ratFunc : K⸨X⸩) = (f : K⸨X⸩) :=
  (isRational_iff_exists_coe_eq.1 hf).choose_spec

/-- The value of a rational series `f` is the only rational function with Laurent expansion `f`. -/
theorem ratFunc_eq_iff (hf : IsRational f) {r : RatFunc K} :
    hf.ratFunc = r ↔ (f : K⸨X⸩) = (r : K⸨X⸩) := by
  rw [← coe_ratFunc hf, (algebraMap (RatFunc K) K⸨X⸩).injective.eq_iff]

/-- The value of a rational series `f` is the quotient `P / Q` of two polynomials, with `Q ≠ 0`, if
and only if `f * Q = P`. -/
theorem ratFunc_eq_div_iff (hf : IsRational f) {P Q : K[X]} (hQ : Q ≠ 0) :
    hf.ratFunc = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q ↔
      f * (Q : K⟦X⟧) = P := by
  rw [ratFunc_eq_iff, RatFunc.coe_eq_coe_div_iff hQ, mul_comm]

/-- Two rational series with the same value are equal. -/
@[simp]
theorem ratFunc_inj (hf : IsRational f) (hg : IsRational g) : hf.ratFunc = hg.ratFunc ↔ f = g := by
  rw [ratFunc_eq_iff, coe_ratFunc, HahnSeries.ofPowerSeries_injective.eq_iff]

/-- The value of a rational series vanishes only for the series `0`. -/
@[simp]
theorem ratFunc_eq_zero_iff (hf : IsRational f) : hf.ratFunc = 0 ↔ f = 0 := by
  rw [ratFunc_eq_iff, map_zero, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]

/-! ### Compatibility with the ring operations

The simp lemmas for sums, products and so on have the rationality of the operands as side
conditions, so `simp` needs the proofs of rationality as arguments. -/

/-- The value of a polynomial is the polynomial. -/
@[simp]
theorem ratFunc_coe {p : K[X]} (hp : IsRational (p : K⟦X⟧)) :
    hp.ratFunc = algebraMap K[X] (RatFunc K) p :=
  hp.ratFunc_eq_iff.2 (RatFunc.coe_coe p)

/-- The value of a constant power series is the constant rational function. -/
@[simp]
theorem ratFunc_C {c : K} (hc : IsRational (C c : K⟦X⟧)) : hc.ratFunc = RatFunc.C c :=
  hc.ratFunc_eq_iff.2 (by simp)

/-- The value of the variable `X` is the variable of `K(X)`. -/
@[simp]
theorem ratFunc_X (hX : IsRational (X : K⟦X⟧)) : hX.ratFunc = RatFunc.X :=
  hX.ratFunc_eq_iff.2 (by simp)

/-- The value of the series `0` is `0`. -/
@[simp]
theorem ratFunc_zero (h : IsRational (0 : K⟦X⟧)) : h.ratFunc = 0 :=
  h.ratFunc_eq_iff.2 (by simp)

/-- The value of the series `1` is `1`. -/
@[simp]
theorem ratFunc_one (h : IsRational (1 : K⟦X⟧)) : h.ratFunc = 1 :=
  h.ratFunc_eq_iff.2 (by simp)

/-- The value of a sum of rational series is the sum of their values. -/
@[simp]
theorem ratFunc_add (hf : IsRational f) (hg : IsRational g) :
    (hf.add hg).ratFunc = hf.ratFunc + hg.ratFunc :=
  (ratFunc_eq_iff _).2 (by simp)

/-- The value of a product of rational series is the product of their values. -/
@[simp]
theorem ratFunc_mul (hf : IsRational f) (hg : IsRational g) :
    (hf.mul hg).ratFunc = hf.ratFunc * hg.ratFunc :=
  (ratFunc_eq_iff _).2 (by simp)

/-- The value of the negative of a rational series is the negative of its value. -/
@[simp]
theorem ratFunc_neg (hf : IsRational f) : hf.neg.ratFunc = -hf.ratFunc :=
  (ratFunc_eq_iff _).2 (by simp)

/-- The value of a difference of rational series is the difference of their values. -/
@[simp]
theorem ratFunc_sub (hf : IsRational f) (hg : IsRational g) :
    (hf.sub hg).ratFunc = hf.ratFunc - hg.ratFunc :=
  (ratFunc_eq_iff _).2 (by simp)

/-- The value of a scalar multiple of a rational series is the scalar multiple of its value. -/
@[simp]
theorem ratFunc_smul (hf : IsRational f) (c : K) : (hf.smul c).ratFunc = c • hf.ratFunc :=
  (ratFunc_eq_iff _).2 (by simp [smul_eq_C_mul, RatFunc.smul_eq_C_mul])

/-- The value of a power of a rational series is the power of its value. -/
@[simp]
theorem ratFunc_pow (hf : IsRational f) (n : ℕ) : (hf.pow n).ratFunc = hf.ratFunc ^ n :=
  (ratFunc_eq_iff _).2 (by simp)

/-- An identity between the values of two rational series, up to a scalar and an integral power
`X ^ (r - s)`, is the identity between the series with the denominator `X ^ s` cleared. -/
theorem ratFunc_eq_C_mul_X_zpow_mul_iff (hf : IsRational f) (hg : IsRational g) (c : K)
    (r s : ℕ) :
    hf.ratFunc = RatFunc.C c * RatFunc.X ^ (r - s : ℤ) * hg.ratFunc ↔
      X ^ s * f = C c * (X ^ r * g) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hl : ((isRational_X.pow s).mul hf).ratFunc = RatFunc.X ^ s * hf.ratFunc := by
    rw [ratFunc_mul (isRational_X.pow s) hf, ratFunc_pow isRational_X, ratFunc_X]
  have hr : ((isRational_C c).mul ((isRational_X.pow r).mul hg)).ratFunc =
      RatFunc.C c * (RatFunc.X ^ r * hg.ratFunc) := by
    rw [ratFunc_mul (isRational_C c) ((isRational_X.pow r).mul hg),
      ratFunc_mul (isRational_X.pow r) hg, ratFunc_pow isRational_X, ratFunc_X, ratFunc_C]
  rw [← ratFunc_inj ((isRational_X.pow s).mul hf)
    ((isRational_C c).mul ((isRational_X.pow r).mul hg)), hl, hr, zpow_sub₀ hX, zpow_natCast,
    zpow_natCast]
  field_simp

/-! ### Exact quotients -/

/-- **Exact quotients of rational series are rational**: over a field, if the product `g * h` and
the factor `g ≠ 0` are rational power series, then so is `h`. -/
theorem of_mul {h : K⟦X⟧} (hgh : IsRational (g * h)) (hg : IsRational g) (hg0 : g ≠ 0) :
    IsRational h :=
  isRational_iff_exists_coe_eq.2 ⟨hgh.ratFunc / hg.ratFunc, by
    have : (g : K⸨X⸩) ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 hg0
    simp [this]⟩

/-- If `g ≠ 0`, `h` and `g * h` are rational series, the value of `h` is the quotient of the values
of `g * h` and `g`. -/
theorem ratFunc_eq_div_of_mul {h : K⟦X⟧} (hh : IsRational h) (hgh : IsRational (g * h))
    (hg : IsRational g) (hg0 : g ≠ 0) : hh.ratFunc = hgh.ratFunc / hg.ratFunc := by
  rw [eq_div_iff (hg.ratFunc_eq_zero_iff.not.2 hg0), mul_comm, ← ratFunc_mul]

/-- The value of the inverse of a rational series with nonzero constant coefficient is the inverse
of its value. -/
@[simp]
theorem ratFunc_inv (hf : IsRational f) (h0 : constantCoeff f ≠ 0) :
    hf.inv.ratFunc = hf.ratFunc⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← ratFunc_mul, ratFunc_eq_iff, PowerSeries.inv_mul_cancel f h0, map_one, map_one]

end IsRational

end PowerSeries
