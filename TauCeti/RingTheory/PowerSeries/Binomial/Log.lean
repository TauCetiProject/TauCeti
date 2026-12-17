/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The formal series of `(1 - X) ^ (-r) * log (1 / (1 - X))`

Over a field of characteristic zero the series of `(1 - X) ^ (-r)` is `∑ₙ (r multichoose n) Xⁿ`
and the series of `log (1 / (1 - X))` is `∑_{n ≥ 1} Xⁿ / n`, written here as `∑ₙ n⁻¹ Xⁿ` with
`0⁻¹ = 0`. This file computes their product: if `r` is not one of `0, -1, -2, …`, the coefficient of
`Xⁿ` is `(r multichoose n) * ∑_{j < n} 1 / (j + r)`
(`PowerSeries.mk_multichoose_mul_mk_natCast_inv`). For `r = 1` these are the harmonic numbers.

Both sides satisfy the recurrence `(n + 1) yₙ₊₁ = (n + r) yₙ + (r multichoose n)` with `y₀ = 0`. For
the product it is the differential equation `(1 - X) Y' = r Y + P`, where `P` is the series of
`(1 - X) ^ (-r)`, which follows from `(1 - X) P' = r P`
(`PowerSeries.one_sub_X_mul_derivative_mk_multichoose`) and
`(1 - X) (∑ₙ n⁻¹ Xⁿ)' = 1` (`PowerSeries.one_sub_X_mul_derivative_mk_natCast_inv`).
-/

public section

namespace PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The series `∑_{n ≥ 1} Xⁿ / n` of `log (1 / (1 - X))`, with constant term `0⁻¹ = 0`, has
derivative `(1 - X)⁻¹`. -/
theorem one_sub_X_mul_derivative_mk_natCast_inv :
    (1 - X) * d⁄dX (mk fun n : ℕ ↦ (n : K)⁻¹) = 1 := by
  have h : d⁄dX (mk fun n : ℕ ↦ (n : K)⁻¹) = mk 1 := by
    ext n
    rw [coeff_derivative, coeff_mk, coeff_mk, Pi.one_apply, ← Nat.cast_add_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero)
  rw [h, mul_comm, mk_one_mul_one_sub_eq_one]

/-- **The series of `(1 - X) ^ (-r) * log (1 / (1 - X))`**: if `r` is not one of `0, -1, -2, …`,
its `n`-th coefficient is `(r multichoose n) * ∑_{j < n} 1 / (j + r)`. -/
theorem mk_multichoose_mul_mk_natCast_inv {r : K} (hr : ∀ m : ℕ, r ≠ -m) :
    mk (Ring.multichoose r) * mk (fun n : ℕ ↦ (n : K)⁻¹) =
      mk fun n ↦ Ring.multichoose r n * ∑ j ∈ Finset.range n, (j + r)⁻¹ := by
  set P : K⟦X⟧ := mk (Ring.multichoose r)
  set L : K⟦X⟧ := mk fun n : ℕ ↦ (n : K)⁻¹
  have hode : (1 - X) * d⁄dX (P * L) = C r * (P * L) + P := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination P * one_sub_X_mul_derivative_mk_natCast_inv (K := K) +
      L * one_sub_X_mul_derivative_mk_multichoose r
  ext n
  rw [coeff_mk]
  induction n with
  | zero => simp [P, L, coeff_mul]
  | succ n ih =>
    have hn : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have hnr : (n : K) + r ≠ 0 := fun h ↦ hr n (eq_neg_of_add_eq_zero_right h)
    -- The recurrences of the product and of the multiset coefficients.
    have hy := congrArg (coeff n) hode
    rw [sub_mul, one_mul, map_sub, coeff_X_mul_derivative, coeff_derivative, map_add, coeff_C_mul,
      ih, coeff_mk] at hy
    have hc := TauCeti.Ring.add_one_nsmul_multichoose_add_one r n
    rw [nsmul_eq_mul, Nat.cast_add_one] at hc
    refine mul_right_cancel₀ hn ?_
    rw [Finset.sum_range_succ]
    linear_combination hy - (∑ j ∈ Finset.range n, ((j : K) + r)⁻¹ + ((n : K) + r)⁻¹) * hc -
      Ring.multichoose r n * mul_inv_cancel₀ hnr

end PowerSeries
