/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Rescaling power series over a normed ring

Over a commutative normed ring with multiplicative norm, the powers of `c` with `c ≠ 0` and
`‖c‖ ≠ 1` are distinct. A series `f` with `f(c X) = c ^ k f(X)` is therefore a multiple of
`X ^ k`.

These corollaries of `PowerSeries.rescale_eq_pow_smul_iff_eq_C_mul_X_pow` are kept apart from
`TauCeti.RingTheory.PowerSeries.Rescale`, so that the algebraic file does not import the normed
ring hierarchy.

## Main results

* `PowerSeries.rescale_eq_pow_smul_iff_eq_C_mul_X_pow_of_norm_ne_one`: for `c ≠ 0` and
  `‖c‖ ≠ 1`, `f(c X) = c ^ k • f(X)` if and only if `f = (coeff k f) X ^ k`. The case `k = 1` is
  `PowerSeries.rescale_eq_smul_iff_eq_C_mul_X_of_norm_ne_one`.
-/

public section

namespace PowerSeries

/-- Over a commutative normed ring with multiplicative norm, for `c ≠ 0` with `‖c‖ ≠ 1`, rescaling
the variable of `f` by `c` equals multiplying `f` by `c ^ k` if and only if `f` is a multiple
`a X ^ k` of `X ^ k`, namely with `a` the coefficient of `X ^ k`. -/
theorem rescale_eq_pow_smul_iff_eq_C_mul_X_pow_of_norm_ne_one {K : Type*} [NormedCommRing K]
    [NormMulClass K] (f : K⟦X⟧) {c : K} (h0 : c ≠ 0) (h1 : ‖c‖ ≠ 1) (k : ℕ) :
    rescale c f = c ^ k • f ↔ f = C (coeff k f) * X ^ k :=
  rescale_eq_pow_smul_iff_eq_C_mul_X_pow f fun _ ↦
    (TauCeti.pow_right_inj_of_norm_ne_one (norm_pos_iff.2 h0) h1).1

/-- Over a commutative normed ring with multiplicative norm, for `c ≠ 0` with `‖c‖ ≠ 1`, rescaling
the variable of `f` by `c` equals multiplying `f` by `c` if and only if `f` is a multiple `a X` of
`X`, namely with `a` the coefficient of `X`. -/
theorem rescale_eq_smul_iff_eq_C_mul_X_of_norm_ne_one {K : Type*} [NormedCommRing K]
    [NormMulClass K] (f : K⟦X⟧) {c : K} (h0 : c ≠ 0) (h1 : ‖c‖ ≠ 1) :
    rescale c f = c • f ↔ f = C (coeff 1 f) * X := by
  simpa only [pow_one] using rescale_eq_pow_smul_iff_eq_C_mul_X_pow_of_norm_ne_one f h0 h1 1

end PowerSeries
