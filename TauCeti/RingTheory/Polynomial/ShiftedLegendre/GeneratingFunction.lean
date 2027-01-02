/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Polynomial.ShiftedLegendre.SecondKindW.Basic
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer.GeneratingFunction
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues
import TauCeti.RingTheory.PowerSeries.Primitive

/-!
# The formal generating function of the Legendre polynomials

Over a field `K` of characteristic zero, the Legendre polynomial `Pₙ(z)` is the shifted Legendre
polynomial `Polynomial.shiftedLegendre n` evaluated at `(1 - z)/2`. This file proves that the formal
power series `G = ∑ₙ Pₙ(z) Xⁿ` is the binomial power `(1 - 2zX + X²)^{-1/2}`, so that
`(1 - 2zX + X²) G² = 1`, and uses it to write the polynomials `Wₙ` of DLMF 14.7.3 as

`Wₙ(z) = ∑_{j ≤ n} Pⱼ(z) P_{n-j}(z) / (j + 1)`.

For the latter, let `I = ∑ₙ P_{n-1}(z) Xⁿ / n` be the primitive of `G`. The series `I G` satisfies
`(1 - 2zX + X²) (I G)' = (z - X) I G + 1`, whose coefficients are Bonnet's recurrence for the `Wₙ`.

## Main results

* `TauCeti.mk_legP_eq_binomialPow`: the generating function `G` as the formal binomial power
  `(1 - 2zX + X²)^{-1/2}`.
* `TauCeti.mul_mk_legP_sq_eq_one`: the formal identity `(1 - 2zX + X²) G² = 1`.
* `TauCeti.legendreW_eq_sum_range_mul`, `TauCeti.legendreW_eq_sum_Icc_mul`: the polynomial `Wₙ` as
  a sum of products of Legendre polynomials, indexed from `0` and from `1`.

In the theorem names, `legP` stands for `Pₙ(z)`, that is, for the evaluation
`((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2)` displayed in the statements; it
is not a separate definition.

## Attribution

The formal identity is adapted from lean-DLMF (https://github.com/bjbraams/lean-DLMF),
`DLMF/Legendre/GeneratingPolynomials.lean` (`GeneratingSeries.quadratic_generatingSeries_sq`),
rewritten for Mathlib's `Polynomial.shiftedLegendre`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 14.7.3, 14.7.4, 14.7.19.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K]

/-- **The formal generating function of the Legendre polynomials**: in `K⟦X⟧`, the series
`∑ₙ Pₙ(z) Xⁿ` is the formal binomial power `(1 - 2zX + X²)^{-1/2}`. It is the case `λ = 1/2` of
`Polynomial.mk_eval_gegenbauer`. -/
theorem mk_legP_eq_binomialPow (z : K) :
    (PowerSeries.mk fun n => ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2)) =
      (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries K).binomialPow
        (-(1 / 2) : K) := by
  simp only [← mk_eval_gegenbauer, eval_gegenbauer_one_div_two]

/-- The formal generating function `G = ∑ₙ Pₙ(z) Xⁿ` of the Legendre polynomials satisfies
`(1 - 2zX + X²) G² = 1` in `K⟦X⟧`. -/
theorem mul_mk_legP_sq_eq_one (z : K) :
    (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
        (PowerSeries.mk fun n =>
          ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2)) ^ 2 = 1 := by
  rw [mk_legP_eq_binomialPow, mul_comm]
  exact PowerSeries.pow_binomialPow_mul_eq_one (by simp) (by norm_num)

/-- If `I' = G` for the formal generating function `G = ∑ₙ Pₙ(z) Xⁿ`, then
`(1 - 2zX + X²) (I G)' = (z - X) I G + 1`. -/
private theorem mul_derivative_mul_mk_legP (z : K) {G I : PowerSeries K}
    (hG : G = PowerSeries.mk fun n =>
      ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2))
    (hI : PowerSeries.derivative I = G) :
    (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.derivative (I * G) =
      (PowerSeries.C z - PowerSeries.X) * (I * G) + 1 := by
  have hsq := mul_mk_legP_sq_eq_one z
  have hODE := PowerSeries.mul_derivative_binomialPow_one_sub_C_mul_X_add_X_sq z (-(1 / 2) : K)
  rw [← mk_legP_eq_binomialPow, ← hG, show (2 * -(1 / 2) : K) = -1 by norm_num, neg_one_smul]
    at hODE
  rw [← hG] at hsq
  rw [Derivation.leibniz, hI, smul_eq_mul, smul_eq_mul]
  linear_combination I * hODE + hsq

/-- **The polynomial `Wₙ` as a sum of products of Legendre polynomials** (DLMF 14.7.4):
`Wₙ(z) = ∑_{j ≤ n} Pⱼ(z) P_{n-j}(z) / (j + 1)`. -/
theorem legendreW_eq_sum_range_mul (n : ℕ) (z : K) :
    legendreW n z = ∑ j ∈ range (n + 1),
      ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2) *
        ((shiftedLegendre (n - j)).map (Int.castRingHom K)).eval ((1 - z) / 2) / (j + 1) := by
  set p : ℕ → K := fun j => ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2)
    with hp
  set G : PowerSeries K := .mk p
  set I : PowerSeries K := PowerSeries.primitive G
  -- The sum is the coefficient of `X ^ (n + 1)` in `I * G`.
  have hS (n : ℕ) : PowerSeries.coeff (n + 1) (I * G) =
      ∑ j ∈ range (n + 1), p j * p (n - j) / (j + 1) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [I, G, Algebra.smul_def, div_eq_inv_mul, mul_assoc]
  have hV := mul_derivative_mul_mk_legP z rfl (PowerSeries.derivative_primitive G)
  have hrec (n : ℕ) : ((n : K) + 3) * PowerSeries.coeff (n + 3) (I * G) =
      (2 * n + 5) * z * PowerSeries.coeff (n + 2) (I * G) -
        ((n : K) + 2) * PowerSeries.coeff (n + 1) (I * G) := by
    have h := congrArg (PowerSeries.coeff (n + 2)) hV
    simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_one] at h
    push_cast at h
    simp at h
    linear_combination h
  rw [← hS]
  induction n using Nat.twoStepInduction with
  | zero => simp [hS, hp]
  | one =>
    simp only [hS, sum_range_succ, legendreW_one, hp, legP_one, range_one, sum_singleton]
    simp
    ring
  | more n ih₀ ih₁ =>
    have hn : (n : K) + 3 ≠ 0 := by exact_mod_cast (n + 2).succ_ne_zero
    refine mul_left_cancel₀ hn ?_
    rw [legendreW_succ_succ, hrec, ih₀, ih₁]

/-- **The polynomial `Wₙ` as a sum of products of Legendre polynomials**, indexed from `1`:
`W_{k-1}(z) = ∑_{1 ≤ j ≤ k} P_{j-1}(z) P_{k-j}(z) / j`, for `k = n + 1`. -/
theorem legendreW_eq_sum_Icc_mul (n : ℕ) (z : K) :
    legendreW n z = ∑ j ∈ Icc 1 (n + 1),
      ((shiftedLegendre (j - 1)).map (Int.castRingHom K)).eval ((1 - z) / 2) *
        ((shiftedLegendre (n + 1 - j)).map (Int.castRingHom K)).eval ((1 - z) / 2) / j := by
  rw [legendreW_eq_sum_range_mul, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel_left, show n + 1 - (1 + j) = n - j by omega]
  push_cast
  rw [add_comm (1 : K)]

end TauCeti
