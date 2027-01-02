/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussPolynomial
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# Derivatives of the shifted Legendre polynomials

Mathlib's shifted Legendre polynomial `P*ₙ = shiftedLegendre n` has integer coefficients, and
`Pₙ(x) = P*ₙ((1 - x)/2)` is the Legendre polynomial. We derive the coefficient
relations and derivative formulas over `ℤ`, transport Legendre's equation to arbitrary rings,
and prove uniqueness in bounded degree over commutative rings with `HasUniqueDiv`.

## Main results

* `TauCeti.add_one_sq_mul_coeff_shiftedLegendre_add_one`,
  `TauCeti.sub_mul_coeff_shiftedLegendre_add_one`: the relations between coefficients that are
  adjacent in the power and in the degree.
* `Polynomial.coeff_X_mul_one_sub_X_mul_derivative_derivative_add`: the coefficients of
  `X (1 - X) p'' + (1 - 2X) p' + c p` for any polynomial `p`.
* `TauCeti.X_mul_one_sub_X_mul_derivative_derivative_shiftedLegendre`: Legendre's equation
  `X (1 - X) P*ₙ'' + (1 - 2X) P*ₙ' + n (n + 1) P*ₙ = 0`.
* `TauCeti.X_mul_one_sub_X_mul_derivative_derivative_map_shiftedLegendre` transports the
  equation to any ring.
* `Polynomial.eq_zero_of_natDegree_le_of_legendreEquation` shows that a solution of the
  degree-`n + 1` equation vanishes if its degree is at most `n` and the coefficient ring is
  commutative with `HasUniqueDiv`.
* `TauCeti.derivative_shiftedLegendre_add_two`: `P*ₙ₊₂' = P*ₙ' - 2 (2n + 3) P*ₙ₊₁`.
* `TauCeti.derivative_shiftedLegendre_eq_neg_sum`: `P*ₙ'` as a combination of the `P*ⱼ` with
  `j < n` and `n - j` odd.

## References

* NIST Digital Library of Mathematical Functions, §14.2, <https://dlmf.nist.gov/14.2>.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., 1927, §15·21.
-/

public section

open Polynomial Finset

namespace TauCeti

/-- The coefficients of `P*ₙ` at adjacent powers:
`(k + 1)² cₙ(k + 1) = -(n - k) (n + k + 1) cₙ(k)`. -/
theorem add_one_sq_mul_coeff_shiftedLegendre_add_one (n k : ℕ) :
    ((k : ℤ) + 1) ^ 2 * (shiftedLegendre n).coeff (k + 1) =
      -((n : ℤ) - k) * (n + k + 1) * (shiftedLegendre n).coeff k := by
  rw [coeff_shiftedLegendre, coeff_shiftedLegendre, Nat.choose_symm_add, Nat.choose_symm_add,
    ← Nat.add_assoc]
  have h₂ : ((n : ℤ) + k + 1) * (n + k).choose k = (n + k + 1).choose (k + 1) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + k) k
  have h₁ : (n.choose (k + 1) : ℤ) * (k + 1) = n.choose k * (n - k) := by
    rcases le_or_gt k n with h | h
    · have := Nat.choose_succ_right_eq n k
      zify [h] at this
      exact this
    · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans k.lt_succ_self)]
  rw [pow_succ]
  linear_combination -(-1) ^ k * (n + k + 1).choose (k + 1) * (k + 1) * h₁ +
    (-1) ^ k * n.choose k * (n - k) * h₂

/-- The coefficients of `P*ₙ` and `P*ₙ₊₁` at the same power:
`(n + 1 - k) cₙ₊₁(k) = (n + 1 + k) cₙ(k)`. -/
theorem sub_mul_coeff_shiftedLegendre_add_one (n k : ℕ) :
    ((n : ℤ) + 1 - k) * (shiftedLegendre (n + 1)).coeff k =
      (n + 1 + k) * (shiftedLegendre n).coeff k := by
  rw [coeff_shiftedLegendre, coeff_shiftedLegendre, show n + 1 + k = n + k + 1 by ring]
  have h₂ : ((n : ℤ) + k + 1) * (n + k).choose n = (n + k + 1).choose (n + 1) * (n + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + k) n
  have h₁ : ((n : ℤ) + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
    rcases le_or_gt k (n + 1) with h | h
    · have := Nat.choose_mul_succ_eq n k
      zify [h] at this
      linear_combination -this
    · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (n.lt_succ_self.trans h)]
  linear_combination (-1) ^ k * (n + k + 1).choose (n + 1) * h₁ - (-1) ^ k * n.choose k * h₂

/-- The coefficients of `X (1 - X) p'' + (1 - 2X) p' + c p`. -/
theorem _root_.Polynomial.coeff_X_mul_one_sub_X_mul_derivative_derivative_add {R : Type*}
    [CommRing R] (p : R[X])
    (c : R) (k : ℕ) :
    (X * (1 - X) * derivative (derivative p) + (1 - 2 * X) * derivative p + C c * p).coeff k =
      (k + 1) ^ 2 * p.coeff (k + 1) + (c - k * (k + 1)) * p.coeff k := by
  have h := coeff_gaussEquation (0 : R) 1 1 p k
  simp only [zero_add, one_add_one_eq_two, map_ofNat, map_one, zero_mul, C_0, sub_zero] at h
  rw [coeff_add, h, coeff_C_mul]
  ring

/-- **Legendre's equation** for the shifted Legendre polynomials:
`X (1 - X) P*ₙ'' + (1 - 2X) P*ₙ' + n (n + 1) P*ₙ = 0`. -/
theorem X_mul_one_sub_X_mul_derivative_derivative_shiftedLegendre (n : ℕ) :
    X * (1 - X) * derivative (derivative (shiftedLegendre n)) +
      (1 - 2 * X) * derivative (shiftedLegendre n) +
      C ((n : ℤ) * (n + 1)) * shiftedLegendre n = 0 := by
  ext k
  rw [coeff_X_mul_one_sub_X_mul_derivative_derivative_add, coeff_zero]
  linear_combination add_one_sq_mul_coeff_shiftedLegendre_add_one n k

/-- Legendre's equation after mapping the coefficients to any ring. -/
theorem X_mul_one_sub_X_mul_derivative_derivative_map_shiftedLegendre (R : Type*) [Ring R] (n : ℕ) :
    X * (1 - X) * derivative (derivative ((shiftedLegendre n).map (Int.castRingHom R))) +
      (1 - 2 * X) * derivative ((shiftedLegendre n).map (Int.castRingHom R)) +
        C ((n : R) * (n + 1)) * (shiftedLegendre n).map (Int.castRingHom R) = 0 := by
  simpa [derivative_map] using congrArg (Polynomial.map (Int.castRingHom R))
    (X_mul_one_sub_X_mul_derivative_derivative_shiftedLegendre n)

/-- A polynomial of degree at most `n` solving Legendre's equation of degree `n + 1` vanishes. -/
theorem _root_.Polynomial.eq_zero_of_natDegree_le_of_legendreEquation {R : Type*}
    [CommRing R] [HasUniqueDiv R] {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n)
    (hode : X * (1 - X) * derivative (derivative p) + (1 - 2 * X) * derivative p +
      C (((n : R) + 1) * (n + 2)) * p = 0) : p = 0 := by
  by_contra h
  let k := p.natDegree
  have hk := congrArg (fun q : R[X] ↦ q.coeff k) hode
  have hkn : k < n + 1 := Nat.lt_succ_of_le hp
  have he : ((n : R) + 1) * (n + 2) - k * (k + 1) =
      ↑((n + 1 - k) * (n + k + 2) : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_sub hkn.le]
    push_cast
    ring
  simp only [coeff_X_mul_one_sub_X_mul_derivative_derivative_add,
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < k + 1 from Nat.lt_succ_self k),
    mul_zero, zero_add,
    coeff_zero, he] at hk
  rw [← nsmul_eq_mul, nsmul_eq_zero_iff_right
    (mul_ne_zero (Nat.sub_pos_of_lt hkn).ne' (by omega))] at hk
  exact (leadingCoeff_ne_zero.mpr h) hk

/-- `P*ₙ₊₂' = P*ₙ' - 2 (2n + 3) P*ₙ₊₁`; for the Legendre polynomials,
`Pₙ₊₂' - Pₙ' = (2n + 3) Pₙ₊₁`. -/
theorem derivative_shiftedLegendre_add_two (n : ℕ) :
    derivative (shiftedLegendre (n + 2)) =
      derivative (shiftedLegendre n) - C (2 * (2 * (n : ℤ) + 3)) * shiftedLegendre (n + 1) := by
  ext k
  rw [coeff_sub, coeff_C_mul, coeff_derivative, coeff_derivative]
  have h₁ := add_one_sq_mul_coeff_shiftedLegendre_add_one n k
  have h₂ := add_one_sq_mul_coeff_shiftedLegendre_add_one (n + 2) k
  have h₃ := sub_mul_coeff_shiftedLegendre_add_one n k
  have h₄ := sub_mul_coeff_shiftedLegendre_add_one (n + 1) k
  push_cast at h₂ h₄
  refine mul_left_cancel₀ (show (k : ℤ) + 1 ≠ 0 by positivity) ?_
  linear_combination h₂ - h₁ - (n + k + 3 : ℤ) * h₄ - ((n : ℤ) - k) * h₃

/-- The derivative of a shifted Legendre polynomial as a combination of those of lower degree:
`P*ₙ' = -∑_{j<n} (1 - (-1)^{n-j}) (2j + 1) P*ⱼ`, where only the `j` with `n - j` odd contribute. -/
theorem derivative_shiftedLegendre_eq_neg_sum (n : ℕ) :
    derivative (shiftedLegendre n) =
      -∑ j ∈ range n, C ((1 - (-1) ^ (n - j)) * (2 * (j : ℤ) + 1)) * shiftedLegendre j := by
  induction n using Nat.twoStepInduction with
  | zero => simp [shiftedLegendre_zero]
  | one => norm_num [shiftedLegendre_zero, shiftedLegendre_one]
  | more n ih _ =>
    have hs : ∑ j ∈ range n, C ((1 - (-1) ^ (n + 2 - j)) * (2 * (j : ℤ) + 1)) *
        shiftedLegendre j =
          ∑ j ∈ range n, C ((1 - (-1) ^ (n - j)) * (2 * (j : ℤ) + 1)) * shiftedLegendre j :=
      sum_congr rfl fun j hj ↦ by
        rw [Nat.sub_add_comm (mem_range.1 hj).le, pow_add, neg_one_sq, mul_one]
    rw [derivative_shiftedLegendre_add_two, ih, sum_range_succ, sum_range_succ, hs]
    simp only [Nat.add_sub_cancel_left, show n + 2 - (n + 1) = 1 by omega, neg_one_sq,
      sub_self, zero_mul, C_0, add_zero]
    push_cast
    rw [show 2 * (2 * ((n : ℤ) + 1) + 1) = 2 * (2 * n + 3) by ring]
    ring

end TauCeti
