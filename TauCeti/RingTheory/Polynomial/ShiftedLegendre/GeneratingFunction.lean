/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Polynomial.ShiftedLegendre.SecondKindW
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer.GeneratingFunction
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The formal generating function of the Legendre polynomials

Over a field `K` of characteristic zero, the Legendre polynomial `Pₙ(z)` is the shifted Legendre
polynomial `Polynomial.shiftedLegendre n` evaluated at `(1 - z)/2`. This file proves that the formal
power series `G = ∑ₙ Pₙ(z) Xⁿ` satisfies `(1 - 2zX + X²) G² = 1`, so that it is the binomial power
`(1 - 2zX + X²)^{-1/2}`, and uses it to write the polynomials `Wₙ` of DLMF 14.7.3 as

`Wₙ(z) = ∑_{j ≤ n} Pⱼ(z) P_{n-j}(z) / (j + 1)`.

For the latter, let `I = ∑ₙ P_{n-1}(z) Xⁿ / n` be the primitive of `G`. The series `I G` satisfies
`(1 - 2zX + X²) (I G)' = (z - X) I G + 1`, whose coefficients are Bonnet's recurrence for the `Wₙ`.

## Main results

* `TauCeti.mk_legP_sq_mul_eq_one`: the formal identity `(1 - 2zX + X²) G² = 1`.
* `TauCeti.legendreW_eq_sum_range_mul`: the polynomial `Wₙ` as a sum of products of Legendre
  polynomials.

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

/-- The formal generating function `G = ∑ₙ Pₙ(z) Xⁿ` of the Legendre polynomials satisfies
`(1 - 2zX + X²) G² = 1` in `K⟦X⟧`: `G` is the formal power series of `(1 - 2zX + X²)^{-1/2}`. -/
theorem mk_legP_sq_mul_eq_one (z : K) :
    (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
        (PowerSeries.mk fun n =>
          ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2)) ^ 2 = 1 := by
  set Q : PowerSeries K := 1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2
  have hG : (PowerSeries.mk fun n =>
      ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2)) =
        Q.binomialPow (-(1 / 2) : K) := by
    simp only [Q, ← mk_eval_gegenbauer, eval_gegenbauer_one_div_two]
  rw [hG, mul_comm]
  exact PowerSeries.pow_binomialPow_mul_eq_one (by simp [Q]) (by norm_num)

/-- If `(1 - 2zX + X²) G² = 1` and `I' = G`, then `(1 - 2zX + X²) (I G)' = (z - X) I G + 1`. -/
private theorem derivative_mul_of_sq_mul_eq_one (z : K) {G I : PowerSeries K}
    (hG : (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) * G ^ 2 = 1)
    (hI : PowerSeries.derivative I = G) :
    (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.derivative (I * G) =
      (PowerSeries.C z - PowerSeries.X) * (I * G) + 1 := by
  have hG0 : G ≠ 0 := fun h => by simp [h] at hG
  have hz : (PowerSeries.C (2 * z) : PowerSeries K) = 2 * PowerSeries.C z := by
    rw [map_mul, map_ofNat]
  have hODE : (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.derivative G = (PowerSeries.C z - PowerSeries.X) * G := by
    have h := congrArg PowerSeries.derivative hG
    rw [hz] at h ⊢
    have h2 : PowerSeries.derivative (2 : PowerSeries K) = 0 := by
      rw [← map_ofNat (PowerSeries.C (R := K)) 2, PowerSeries.derivative_C]
    have h0 : (2 : PowerSeries K) ≠ 0 := by
      rw [← map_ofNat (PowerSeries.C (R := K)) 2]
      exact (map_ne_zero_iff _ PowerSeries.C_injective).2 two_ne_zero
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub,
      PowerSeries.derivative_C, PowerSeries.derivative_X, Derivation.map_one_eq_zero, h2,
      smul_eq_mul, nsmul_eq_mul] at h
    refine mul_left_cancel₀ (mul_ne_zero h0 hG0) ?_
    push_cast at h
    linear_combination h
  rw [Derivation.leibniz, hI, smul_eq_mul, smul_eq_mul]
  linear_combination I * hODE + hG

/-- **The polynomial `Wₙ` as a sum of products of Legendre polynomials** (DLMF 14.7.4):
`Wₙ(z) = ∑_{j ≤ n} Pⱼ(z) P_{n-j}(z) / (j + 1)`. -/
theorem legendreW_eq_sum_range_mul (n : ℕ) (z : K) :
    legendreW n z = ∑ j ∈ range (n + 1),
      ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2) *
        ((shiftedLegendre (n - j)).map (Int.castRingHom K)).eval ((1 - z) / 2) / (j + 1) := by
  set p : ℕ → K := fun j => ((shiftedLegendre j).map (Int.castRingHom K)).eval ((1 - z) / 2)
    with hp
  set G : PowerSeries K := .mk p
  set I : PowerSeries K := .mk fun n => p (n - 1) / n
  have hI : PowerSeries.derivative I = G := by
    ext n
    have hn : (n : K) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simp [I, G, PowerSeries.coeff_derivative, hn]
  -- The sum is the coefficient of `X ^ (n + 1)` in `I * G`.
  have hS (n : ℕ) : PowerSeries.coeff (n + 1) (I * G) =
      ∑ j ∈ range (n + 1), p j * p (n - j) / (j + 1) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [I, G, div_mul_eq_mul_div]
  have hV := derivative_mul_of_sq_mul_eq_one z (mk_legP_sq_mul_eq_one z) hI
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

end TauCeti
