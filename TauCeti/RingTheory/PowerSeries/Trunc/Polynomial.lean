/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Truncations of the product of a power series and a polynomial

The truncation below degree `n` of `h * q`, for a power series `h` and a polynomial `q`, is a
combination of truncations of `h` alone: `∑ⱼ qⱼ Xʲ (trunc (n - j) h)`.

## Main results

* `PowerSeries.trunc_mul_X_pow`: the truncation of `h * X ^ j`.
* `PowerSeries.trunc_mul_coe_eq_sum`: the truncation of `h * q` for a polynomial `q`.
-/

public section

namespace PowerSeries

/-- The truncation of `h * X ^ j` below degree `n` is `X ^ j` times the truncation of `h` below
degree `n - j`; for `n ≤ j` both are `0`. -/
theorem trunc_mul_X_pow {R : Type*} [Semiring R] (h : PowerSeries R) (n j : ℕ) :
    trunc n (h * X ^ j) = trunc (n - j) h * Polynomial.X ^ j := by
  ext k
  rw [coeff_trunc, coeff_mul_X_pow', Polynomial.coeff_mul_X_pow', coeff_trunc]
  split_ifs <;> first | rfl | omega

/-- The truncation below degree `n` of the product of a power series `h` and a polynomial `q` of
degree less than `M` is `∑ j < M, qⱼ (trunc (n - j) h) Xʲ`. -/
theorem trunc_mul_coe_eq_sum {R : Type*} [CommSemiring R] (h : PowerSeries R) {q : Polynomial R}
    {M : ℕ} (hq : q.natDegree < M) (n : ℕ) :
    trunc n (h * (q : PowerSeries R)) = ∑ j ∈ Finset.range M,
      Polynomial.C (q.coeff j) * (trunc (n - j) h * Polynomial.X ^ j) := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hq]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, mul_left_comm, trunc_C_mul, trunc_mul_X_pow]

end PowerSeries
