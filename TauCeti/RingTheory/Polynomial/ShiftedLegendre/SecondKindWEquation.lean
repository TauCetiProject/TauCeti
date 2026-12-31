/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.RingTheory.Polynomial.ShiftedLegendre.SecondKindW
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Derivative
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The polynomial `Wₙ` in powers of `(1 - z)/2`, and its differential equation

The polynomial `Wₙ` of degree `n` of the Legendre functions of the second kind,
`Q_{n+1} = P_{n+1} Q₀ - Wₙ`, is defined in
`TauCeti.RingTheory.Polynomial.ShiftedLegendre.SecondKindW` as a combination of Legendre
polynomials, the second form of DLMF 14.7.3. This file proves the first form of DLMF 14.7.3, the
expansion at the singular point `z = 1`. With `u = (1 - z)/2` and the harmonic numbers `Hₛ`,

`Wₙ(z) = ∑_{s=0}^{n} (H_{n+1} - Hₛ) cₛ uˢ`, where `P_{n+1}(z) = ∑ₛ cₛ uˢ`.

As a polynomial in `u`, `Wₙ` is `TauCeti.shiftedLegendreW K n`. Both forms solve the inhomogeneous
Legendre equation `u (1 - u) w'' + (1 - 2u) w' + (n + 1) (n + 2) w = -P*ₙ₊₁'`, with
`P*ₙ₊₁` the shifted Legendre polynomial; a polynomial of degree at most `n` that solves the
homogeneous equation vanishes.

## Main definitions

* `TauCeti.shiftedLegendreW K n`: the polynomial `∑_{s=0}^{n} (H_{n+1} - Hₛ) cₛ uˢ` over a
  division ring `K`.

## Main results

* `TauCeti.X_mul_one_sub_X_mul_derivative_derivative_shiftedLegendreW`: the differential
  equation.
* `TauCeti.legendreW_eq_eval_shiftedLegendreW`: `Wₙ(z)` is the value of `shiftedLegendreW K n` at
  `(1 - z)/2`, over a field of characteristic zero.

## References

* NIST Digital Library of Mathematical Functions, 14.7.3, <https://dlmf.nist.gov/14.7>.
-/

public section

noncomputable section

open Polynomial Finset

namespace TauCeti

/-- The polynomial `∑_{s=0}^{n} (H_{n+1} - Hₛ) cₛ uˢ` in `u`, where `cₛ` are the coefficients of the
shifted Legendre polynomial `P*ₙ₊₁` and `Hₛ` the harmonic numbers. Its value at `u = (1 - z)/2` is
the polynomial `Wₙ(z)` of DLMF 14.7.3. -/
def shiftedLegendreW (K : Type*) [DivisionRing K] (n : ℕ) : K[X] :=
  ∑ s ∈ range (n + 1),
    C (((harmonic (n + 1) - harmonic s : ℚ) : K) * (shiftedLegendre (n + 1)).coeff s) * X ^ s

variable {K : Type*}

theorem shiftedLegendreW_def [DivisionRing K] (n : ℕ) :
    shiftedLegendreW K n = ∑ s ∈ range (n + 1),
      C (((harmonic (n + 1) - harmonic s : ℚ) : K) * (shiftedLegendre (n + 1)).coeff s) * X ^ s :=
  (rfl)

/-- The coefficients of `shiftedLegendreW K n`, also at the powers `s > n`. -/
theorem coeff_shiftedLegendreW [DivisionRing K] (n s : ℕ) :
    (shiftedLegendreW K n).coeff s =
      ((harmonic (n + 1) - harmonic s : ℚ) : K) * (shiftedLegendre (n + 1)).coeff s := by
  rw [shiftedLegendreW_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq (range (n + 1)) s, ite_eq_left_iff, mem_range, not_lt, Nat.succ_le_iff]
  intro hs
  rcases (Nat.succ_le_iff.2 hs).eq_or_lt with rfl | h
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using h), Int.cast_zero, mul_zero]

variable [Field K] [CharZero K]

/-- **The inhomogeneous Legendre equation of `Wₙ`**, in the variable `u = (1 - z)/2`:
`u (1 - u) W'' + (1 - 2u) W' + (n + 1) (n + 2) W = -P*ₙ₊₁'`. -/
theorem X_mul_one_sub_X_mul_derivative_derivative_shiftedLegendreW (n : ℕ) :
    X * (1 - X) * derivative (derivative (shiftedLegendreW K n)) +
        (1 - 2 * X) * derivative (shiftedLegendreW K n) +
        C (((n : K) + 1) * (n + 2)) * shiftedLegendreW K n =
      -derivative ((shiftedLegendre (n + 1)).map (Int.castRingHom K)) := by
  ext s
  have h : ((s : K) + 1) ^ 2 * (shiftedLegendre (n + 1)).coeff (s + 1) =
      -((n + 1 : K) - s) * (n + 1 + s + 1) * (shiftedLegendre (n + 1)).coeff s := by
    exact_mod_cast congrArg (Int.cast : ℤ → K)
      (add_one_sq_mul_coeff_shiftedLegendre_add_one (n + 1) s)
  have hs : (s : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero s
  rw [coeff_X_mul_one_sub_X_mul_derivative_derivative_add, coeff_neg, coeff_derivative, coeff_map,
    coeff_shiftedLegendreW, coeff_shiftedLegendreW, harmonic_succ s, eq_intCast]
  push_cast
  linear_combination (norm := (field_simp; ring))
    ((harmonic (n + 1) : K) - harmonic s) * h

/-- `Wₙ` as a combination of shifted Legendre polynomials, as a polynomial in `u = (1 - z)/2`. -/
private def shiftedLegendreWSum (K : Type*) [Field K] (n : ℕ) : K[X] :=
  ∑ j ∈ range (n + 1),
    C ((1 - (-1 : K) ^ (n + 1 - j)) * (2 * j + 1) / ((n + 1 - j) * (n + j + 2))) *
      (shiftedLegendre j).map (Int.castRingHom K)

/-- One term of `shiftedLegendreWSum` under the operator of Legendre's equation of degree `n + 1`:
the denominator of its coefficient cancels. For `j > n` both sides are `0`. -/
private theorem equation_term (n j : ℕ) :
    X * (1 - X) * derivative (derivative (C ((1 - (-1 : K) ^ (n + 1 - j)) * (2 * j + 1) /
        ((n + 1 - j) * (n + j + 2))) * (shiftedLegendre j).map (Int.castRingHom K))) +
      (1 - 2 * X) * derivative (C ((1 - (-1 : K) ^ (n + 1 - j)) * (2 * j + 1) /
        ((n + 1 - j) * (n + j + 2))) * (shiftedLegendre j).map (Int.castRingHom K)) +
      C (((n : K) + 1) * (n + 2)) * (C ((1 - (-1 : K) ^ (n + 1 - j)) * (2 * j + 1) /
        ((n + 1 - j) * (n + j + 2))) * (shiftedLegendre j).map (Int.castRingHom K)) =
      C ((1 - (-1 : K) ^ (n + 1 - j)) * (2 * j + 1)) *
        (shiftedLegendre j).map (Int.castRingHom K) := by
  rcases lt_or_ge n j with hjn | hjn
  · simp [Nat.sub_eq_zero_of_le hjn]
  have hj : X * (1 - X) * derivative (derivative ((shiftedLegendre j).map
      (Int.castRingHom K))) + (1 - 2 * X) * derivative ((shiftedLegendre j).map
        (Int.castRingHom K)) = -(C ((j : K) * (j + 1)) * (shiftedLegendre j).map
          (Int.castRingHom K)) := by
    have := congrArg (Polynomial.map (Int.castRingHom K))
      (X_mul_one_sub_X_mul_derivative_derivative_shiftedLegendre j)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_ofNat, map_X, ← derivative_map, Polynomial.map_zero, map_mul, map_add,
      map_natCast, map_one, Polynomial.map_natCast] at this
    simp only [map_mul, map_add, map_natCast, map_one]
    linear_combination this
  have h₁ : (n : K) + 1 - j ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast (Nat.lt_succ_of_le hjn).ne')
  have h₂ : (n : K) + j + 2 ≠ 0 := by exact_mod_cast (n + j + 1).succ_ne_zero
  set a : K := (1 - (-1) ^ (n + 1 - j)) * (2 * j + 1) / ((n + 1 - j) * (n + j + 2)) with ha
  have hc : a * (((n : K) + 1) * (n + 2) - j * (j + 1)) =
      (1 - (-1) ^ (n + 1 - j)) * (2 * j + 1) := by
    rw [ha]
    field_simp
    ring
  rw [← hc]
  simp only [derivative_C_mul]
  simp only [map_mul, map_sub, map_add, map_natCast, map_one, map_ofNat] at hj ⊢
  linear_combination C a * hj

/-- A polynomial of degree at most `n` solving Legendre's equation of degree `n + 1` vanishes. -/
private theorem eq_zero_of_equation {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n)
    (hode : X * (1 - X) * derivative (derivative p) + (1 - 2 * X) * derivative p +
      C (((n : K) + 1) * (n + 2)) * p = 0) : p = 0 := by
  have hstep (s : ℕ) (hs : s ≤ n) (h : p.coeff (s + 1) = 0) : p.coeff s = 0 := by
    have hk := congrArg (fun q : K[X] ↦ q.coeff s) hode
    simp only [coeff_X_mul_one_sub_X_mul_derivative_derivative_add, h, mul_zero, zero_add,
      coeff_zero] at hk
    refine (mul_eq_zero.1 hk).resolve_left ?_
    have e : ((n : K) + 1) * (n + 2) - s * (s + 1) = (n + 1 - s) * (n + s + 2) := by ring
    rw [e]
    refine mul_ne_zero (sub_ne_zero.2 ?_) (by exact_mod_cast (n + s + 1).succ_ne_zero)
    exact_mod_cast (Nat.lt_succ_of_le hs).ne'
  ext s
  rw [coeff_zero]
  rcases le_or_gt s (n + 1) with hs | hs
  · induction hs using Nat.decreasingInduction with
    | self => exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp)
    | of_succ s hs ih => exact hstep s (Nat.lt_succ_iff.1 hs) ih
  · exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt (n.lt_succ_self.trans hs))

omit [CharZero K] in
private theorem natDegree_shiftedLegendreWSum_le (n : ℕ) :
    (shiftedLegendreWSum K n).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun j hj ↦ (natDegree_C_mul_le _ _).trans <|
    natDegree_map_le.trans <| by simpa using Nat.lt_succ_iff.1 (mem_range.1 hj)

/-- **The first form of DLMF 14.7.3**: `Wₙ(z) = ∑_{s=0}^{n} (H_{n+1} - Hₛ) cₛ ((1 - z)/2)ˢ`, where
`cₛ` are the coefficients of the shifted Legendre polynomial of degree `n + 1`. -/
theorem legendreW_eq_eval_shiftedLegendreW (n : ℕ) (z : K) :
    legendreW n z = (shiftedLegendreW K n).eval ((1 - z) / 2) := by
  have hW : shiftedLegendreWSum K n = shiftedLegendreW K n := by
    have hdeg : (shiftedLegendreW K n).natDegree ≤ n := by
      rw [shiftedLegendreW_def]
      exact natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hj))
    have hsub := (natDegree_sub_le (shiftedLegendreWSum K n) (shiftedLegendreW K n)).trans
      (max_le (natDegree_shiftedLegendreWSum_le n) hdeg)
    have hode : X * (1 - X) * derivative (derivative (shiftedLegendreWSum K n)) +
        (1 - 2 * X) * derivative (shiftedLegendreWSum K n) +
        C (((n : K) + 1) * (n + 2)) * shiftedLegendreWSum K n =
          -derivative ((shiftedLegendre (n + 1)).map (Int.castRingHom K)) := by
      rw [derivative_map, derivative_shiftedLegendre_eq_neg_sum, Polynomial.map_neg, neg_neg,
        Polynomial.map_sum, shiftedLegendreWSum]
      simp only [derivative_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ (equation_term n j).trans ?_
      rw [Polynomial.map_mul, map_C]
      simp
    refine sub_eq_zero.1 (eq_zero_of_equation hsub ?_)
    simp only [derivative_sub]
    linear_combination hode -
      X_mul_one_sub_X_mul_derivative_derivative_shiftedLegendreW (K := K) n
  rw [legendreW_eq_sum_range, ← hW, shiftedLegendreWSum, eval_finsetSum]
  simp only [eval_mul, eval_C]

end TauCeti
