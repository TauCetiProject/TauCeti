/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.SphericalHarmonic
public import TauCeti.Analysis.InnerProductSpace.Sphere.SphericalCoordinates
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Herglotz's generating function for spherical harmonics

The exponential of a suitable linear function on the sphere is the sum over the degrees of
finite linear combinations of spherical harmonics. The coefficients are obtained from the
differential relations of the Legendre polynomials.

## Main results

* `TauCeti.SU2.hasSum_herglotz`: Herglotz's generating function.

## References

* NIST *Digital Library of Mathematical Functions*, 14.30.8_5,
  <https://dlmf.nist.gov/14.30.E8_5>.
-/

public section

noncomputable section

open Complex Polynomial Finset
open scoped Real

namespace TauCeti.SU2

private def legCoeff (z : ℂ) (n k : ℕ) : ℂ :=
  aeval z (derivative^[k] (jacobi (0 : ℝ) 0 n)) / ((n + k).factorial : ℂ)

private def legGen (z a b : ℂ) (n : ℕ) : ℂ :=
  legCoeff z n 0 + ∑ k ∈ range n, (a ^ (k + 1) + b ^ (k + 1)) * legCoeff z n (k + 1)

private theorem legCoeff_eq_zero (z : ℂ) {n k : ℕ} (h : n < k) : legCoeff z n k = 0 := by
  rw [legCoeff, iterate_derivative_eq_zero ((natDegree_jacobi_le _ _ _).trans_lt h)]
  simp

private theorem legGen_eq_sum (z a b : ℂ) {n m : ℕ} (hm : n ≤ m) :
    legGen z a b n =
      legCoeff z n 0 + ∑ k ∈ range m, (a ^ (k + 1) + b ^ (k + 1)) * legCoeff z n (k + 1) := by
  rw [legGen]
  congr 1
  apply Finset.sum_subset (Finset.range_mono hm)
  intro k _ hk
  rw [legCoeff_eq_zero z (by simp only [mem_range, not_lt] at hk; omega), mul_zero]

private theorem legCoeff_succ_zero (z : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * legCoeff z (n + 1) 0 =
      z * legCoeff z n 0 - (1 - z ^ 2) * legCoeff z n 1 := by
  have h := congrArg (aeval z) (one_sub_X_sq_mul_derivative_jacobi_zero_zero (R := ℝ) n)
  simp only [map_mul, map_sub, map_one, map_pow, map_add, map_natCast, aeval_X] at h
  simp only [legCoeff, add_zero, Function.iterate_zero, id_eq, Function.iterate_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination h

private theorem normalized_fraction_identity (A B C D z p q F m : ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h : 2 * m * A = 2 * q * z * B + q * p * C - (1 - z ^ 2) * D) :
    m * (A / (q * (p * F))) =
      z * (B / (p * F)) + 1 / 2 * (C / F) - (1 - z ^ 2) / 2 * (D / (q * (p * F))) := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  have hm : m * A = q * z * B + q * p * C / 2 - (1 - z ^ 2) * D / 2 := by
    linear_combination (1 / 2 : ℂ) * h
  rw [← mul_div_assoc, hm]
  field_simp

private theorem legCoeff_succ_succ (z : ℂ) (n k : ℕ) :
    ((n : ℂ) + 1) * legCoeff z (n + 1) (k + 1) =
      z * legCoeff z n (k + 1) + (1 / 2) * legCoeff z n k -
        ((1 - z ^ 2) / 2) * legCoeff z n (k + 2) := by
  have h := congrArg (aeval z) (two_mul_iterate_derivative_jacobi_zero_zero_succ (R := ℝ) n k)
  simp only [map_mul, map_sub, map_one, map_pow, map_add, map_natCast, map_ofNat, aeval_X] at h
  have e1 : n + 1 + (k + 1) = (n + k + 1) + 1 := by omega
  have e2 : n + (k + 1) = n + k + 1 := by omega
  have e3 : n + (k + 2) = (n + k + 1) + 1 := by omega
  simp only [legCoeff, e1, e2, e3, Nat.factorial_succ (n + k + 1), Nat.factorial_succ (n + k),
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : ℂ) + k + 1) ≠ 0 := by
    exact_mod_cast (show n + k + 1 ≠ 0 by omega)
  have hn2 : ((n : ℂ) + k + 1 + 1) ≠ 0 := by
    exact_mod_cast (show n + k + 1 + 1 ≠ 0 by omega)
  apply normalized_fraction_identity _ _ _ _ _ _ _ _ _ hn1 hn2
  linear_combination h

private theorem legGen_split (z a b : ℂ) (n : ℕ) :
    legGen z a b n =
      (∑ k ∈ range (n + 3), a ^ k * legCoeff z n k) +
        ∑ k ∈ range (n + 2), b ^ (k + 1) * legCoeff z n (k + 1) := by
  rw [legGen_eq_sum z a b (n := n) (m := n + 2) (by omega),
    Finset.sum_range_succ' _ (n + 2)]
  simp only [pow_zero, one_mul, add_mul, Finset.sum_add_distrib]
  ring

private theorem legCoeff_straight (z a : ℂ) (n : ℕ) :
    a / 2 * ∑ k ∈ range (n + 3), a ^ k * legCoeff z n k =
      ∑ j ∈ range (n + 2), a ^ (j + 1) * ((1 / 2) * legCoeff z n j) := by
  rw [Finset.sum_range_succ _ (n + 2),
    legCoeff_eq_zero z (n := n) (k := n + 2) (by omega)]
  simp only [mul_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem legCoeff_cross (z a b : ℂ) (hab : a * b = -(1 - z ^ 2)) (n : ℕ) :
    a / 2 * ∑ k ∈ range (n + 2), b ^ (k + 1) * legCoeff z n (k + 1) =
      -(1 - z ^ 2) / 2 * legCoeff z n 1 +
        ∑ j ∈ range (n + 2), b ^ (j + 1) * (-((1 - z ^ 2) / 2) * legCoeff z n (j + 2)) := by
  rw [Finset.sum_range_succ']
  simp only [mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · simp only [zero_add, pow_one]
    linear_combination (legCoeff z n 1 / 2) * hab
  · rw [Finset.sum_range_succ _ (n + 1),
      legCoeff_eq_zero z (n := n) (k := n + 1 + 2) (by omega)]
    simp only [mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    linear_combination (b ^ (j + 1) * legCoeff z n (j + 2) / 2) * hab

private theorem mul_legGen (z a b : ℂ) (hab : a * b = -(1 - z ^ 2)) (n : ℕ) :
    (z + a / 2 + b / 2) * legGen z a b n = ((n : ℂ) + 1) * legGen z a b (n + 1) := by
  have hba : b * a = -(1 - z ^ 2) := by rw [mul_comm, hab]
  have hsym : legGen z b a n = legGen z a b n := by
    simp only [legGen, add_comm (b ^ _) (a ^ _)]
  have lhs :
      (z + a / 2 + b / 2) * legGen z a b n =
        z * legGen z a b n +
          (a / 2 * ∑ k ∈ range (n + 3), a ^ k * legCoeff z n k +
            a / 2 * ∑ k ∈ range (n + 2), b ^ (k + 1) * legCoeff z n (k + 1)) +
          (b / 2 * ∑ k ∈ range (n + 3), b ^ k * legCoeff z n k +
            b / 2 * ∑ k ∈ range (n + 2), a ^ (k + 1) * legCoeff z n (k + 1)) := by
    rw [← mul_add, ← mul_add, ← legGen_split, ← legGen_split, hsym]
    ring
  have rhs :
      ((n : ℂ) + 1) * legGen z a b (n + 1) =
        (z * legCoeff z n 0 - (1 - z ^ 2) * legCoeff z n 1) +
          ∑ j ∈ range (n + 2), (a ^ (j + 1) + b ^ (j + 1)) *
            (z * legCoeff z n (j + 1) + (1 / 2) * legCoeff z n j -
              ((1 - z ^ 2) / 2) * legCoeff z n (j + 2)) := by
    rw [legGen_eq_sum z a b (n := n + 1) (m := n + 2) (by omega), mul_add, Finset.mul_sum,
      legCoeff_succ_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← legCoeff_succ_succ]
    ring
  rw [lhs, rhs, legCoeff_straight, legCoeff_straight, legCoeff_cross z a b hab,
    legCoeff_cross z b a hba, legGen_eq_sum z a b (n := n) (m := n + 2) (by omega),
    mul_add z, Finset.mul_sum]
  have hsum :
      (∑ j ∈ range (n + 2), z * ((a ^ (j + 1) + b ^ (j + 1)) * legCoeff z n (j + 1))) +
        (∑ j ∈ range (n + 2), a ^ (j + 1) * ((1 / 2) * legCoeff z n j)) +
        (∑ j ∈ range (n + 2), b ^ (j + 1) * (-((1 - z ^ 2) / 2) * legCoeff z n (j + 2))) +
        (∑ j ∈ range (n + 2), b ^ (j + 1) * ((1 / 2) * legCoeff z n j)) +
        (∑ j ∈ range (n + 2), a ^ (j + 1) * (-((1 - z ^ 2) / 2) * legCoeff z n (j + 2))) =
      ∑ j ∈ range (n + 2), (a ^ (j + 1) + b ^ (j + 1)) *
        (z * legCoeff z n (j + 1) + (1 / 2) * legCoeff z n j -
          ((1 - z ^ 2) / 2) * legCoeff z n (j + 2)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linear_combination hsum

private theorem pow_div_factorial_eq_legGen (z a b : ℂ) (hab : a * b = -(1 - z ^ 2))
    (n : ℕ) : (z + a / 2 + b / 2) ^ n / (n.factorial : ℂ) = legGen z a b n := by
  induction n with
  | zero => simp [legGen, legCoeff, jacobi_zero]
  | succ n ih =>
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_left_cancel₀ hn
    rw [← mul_legGen z a b hab, ← ih, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp

private def herglotzTerm (n i : ℕ) (θ φ : ℝ) (μ : ℂ) : ℂ :=
  μ ^ ((i : ℤ) - n) * sphericalHarmonic n i (spherePoint θ φ) /
    (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) * ((2 * n - i).factorial : ℝ)) : ℂ)

private theorem herglotz_normalization (n p q : ℕ) :
    Real.sqrt (4 * π) * Real.sqrt ((2 * n + 1) / (4 * π) * ((q.factorial : ℝ) / p.factorial)) /
        Real.sqrt ((2 * n + 1) * (p.factorial : ℝ) * q.factorial) =
      1 / (p.factorial : ℝ) := by
  have h1 : 0 ≤ Real.sqrt (4 * π) *
      Real.sqrt ((2 * n + 1) / (4 * π) * ((q.factorial : ℝ) / p.factorial)) /
        Real.sqrt ((2 * n + 1) * (p.factorial : ℝ) * q.factorial) := by positivity
  have h2 : (0 : ℝ) ≤ 1 / (p.factorial : ℝ) := by positivity
  apply (sq_eq_sq₀ h1 h2).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

/-- Cancelling the normalizations of a spherical harmonic: if its expression is a normalized
Legendre derivative times the phase `w`, then `√(4π)` times its Herglotz term is the weighted
phase times the Legendre coefficient. -/
private theorem sqrt_mul_herglotzTerm_of_eq (n i k q : ℕ) (θ φ : ℝ) (μ w : ℂ)
    (hd : ((2 * n + 1) : ℝ) * (i.factorial : ℝ) * ((2 * n - i).factorial : ℝ) =
      ((2 * n + 1) : ℝ) * ((n + k).factorial : ℝ) * (q.factorial : ℝ))
    (hY : sphericalHarmonic n i (spherePoint θ φ) =
      (Real.sqrt (((2 * n + 1) : ℝ) / (4 * π) *
        ((q.factorial : ℝ) / ((n + k).factorial : ℝ))) : ℂ) * w *
        ((((derivative^[k]) (jacobi (0 : ℝ) 0 n)).eval (Real.cos θ) : ℝ) : ℂ)) :
    (Real.sqrt (4 * π) : ℂ) * herglotzTerm n i θ φ μ =
      (μ ^ ((i : ℤ) - n) * w) * legCoeff (Real.cos θ) n k := by
  have hn := congrArg (fun x : ℝ => (x : ℂ)) (herglotz_normalization n (n + k) q)
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_natCast] at hn
  have he : (((((derivative^[k]) (jacobi (0 : ℝ) 0 n)).eval (Real.cos θ)) : ℝ) : ℂ) =
      aeval (Real.cos θ : ℂ) ((derivative^[k]) (jacobi (0 : ℝ) 0 n)) :=
    Polynomial.ofReal_eval (K := ℂ) _ _
  rw [herglotzTerm, hY, hd, legCoeff, ← he]
  set S : ℂ := (Real.sqrt (4 * π) : ℂ)
  set N : ℂ := (Real.sqrt (((2 * n + 1) : ℝ) / (4 * π) *
    ((q.factorial : ℝ) / ((n + k).factorial : ℝ))) : ℂ)
  set D : ℂ := (Real.sqrt (((2 * n + 1) : ℝ) * ((n + k).factorial : ℝ) *
    (q.factorial : ℝ)) : ℂ)
  set P : ℂ := ((((derivative^[k]) (jacobi (0 : ℝ) 0 n)).eval (Real.cos θ) : ℝ) : ℂ)
  set F : ℂ := ((n + k).factorial : ℂ)
  calc
    S * (μ ^ ((i : ℤ) - n) * (N * w * P) / D)
        = (S * N / D) * ((μ ^ ((i : ℤ) - n) * w) * P) := by ring
    _ = (1 / F) * ((μ ^ ((i : ℤ) - n) * w) * P) := by rw [hn]
    _ = (μ ^ ((i : ℤ) - n) * w) * (P / F) := by ring

private theorem herglotz_positive (n k : ℕ) (θ φ : ℝ) (μ : ℂ) :
    (Real.sqrt (4 * π) : ℂ) * herglotzTerm n (n + k) θ φ μ =
      (-(μ * Real.sin θ * exp (φ * I))) ^ k * legCoeff (Real.cos θ) n k := by
  rcases le_or_gt k n with _ | hk
  · have hY := sphericalHarmonic_of_le (by omega : n ≤ n + k) (spherePoint θ φ)
    rw [spherePoint_apply_two, spherePoint_zero_add_I_mul_one, Nat.add_sub_cancel_left] at hY
    rw [sqrt_mul_herglotzTerm_of_eq n (n + k) k (2 * n - (n + k)) θ φ μ _ rfl hY,
      show (((n + k : ℕ) : ℤ) - n) = (k : ℤ) by push_cast; ring, zpow_natCast, ← mul_pow]
    congr 2
    ring
  · have hi : 2 * n < n + k := by omega
    simp [herglotzTerm, sphericalHarmonic_eq_zero_of_two_mul_lt hi, legCoeff_eq_zero _ hk]

private theorem herglotz_negative (n k : ℕ) (hk : k ≤ n) (θ φ : ℝ) (μ : ℂ) :
    (Real.sqrt (4 * π) : ℂ) * herglotzTerm n (n - k) θ φ μ =
      (μ⁻¹ * Real.sin θ * exp (-(φ * I))) ^ k * legCoeff (Real.cos θ) n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using herglotz_positive n 0 θ φ μ
  · have hidx : 2 * n - (n - k) = n + k := by omega
    have hY := sphericalHarmonic_of_lt (by omega : n - k < n) (spherePoint θ φ)
    rw [spherePoint_apply_two, spherePoint_zero_sub_I_mul_one, Nat.sub_sub_self hk, hidx] at hY
    have hd : ((2 * n + 1) : ℝ) * ((n - k).factorial : ℝ) *
        ((2 * n - (n - k)).factorial : ℝ) =
        ((2 * n + 1) : ℝ) * ((n + k).factorial : ℝ) * ((n - k).factorial : ℝ) := by
      rw [hidx]
      ring
    rw [sqrt_mul_herglotzTerm_of_eq n (n - k) k (n - k) θ φ μ _ hd hY,
      show (((n - k : ℕ) : ℤ) - n) = -(k : ℤ) by push_cast [Nat.cast_sub hk]; ring]
    simp only [zpow_neg, zpow_natCast]
    rw [← inv_pow, ← mul_pow]
    congr 2
    ring

private theorem herglotz_inner (n : ℕ) (t r θ φ : ℝ) (μ : ℂ) (hμ : μ ≠ 0) :
    (Real.sqrt (4 * π) : ℂ) *
        ∑ i ∈ Finset.range (2 * n + 1),
          ((t : ℂ) ^ n * (r : ℂ) ^ n * μ ^ ((i : ℤ) - n) *
              sphericalHarmonic n i (spherePoint θ φ)) /
            (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) *
              ((2 * n - i).factorial : ℝ)) : ℂ) =
      (n.factorial : ℂ)⁻¹ *
        ((t : ℂ) * r * ((Real.cos θ : ℂ) + (-(μ * Real.sin θ * exp (φ * I))) / 2 +
          (μ⁻¹ * Real.sin θ * exp (-(φ * I))) / 2)) ^ n := by
  set u : ℂ := μ * Real.sin θ * exp (φ * I)
  set v : ℂ := μ⁻¹ * Real.sin θ * exp (-(φ * I))
  have huv : (-u) * v = -(1 - (Real.cos θ : ℂ) ^ 2) := by
    have he : exp ((φ : ℂ) * I) * exp (-((φ : ℂ) * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hs : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    calc
      (-u) * v = -(μ * μ⁻¹) * (Real.sin θ : ℂ) ^ 2 *
          (exp ((φ : ℂ) * I) * exp (-((φ : ℂ) * I))) := by
            simp only [u, v]
            ring
      _ = -(1 - (Real.cos θ : ℂ) ^ 2) := by
        rw [mul_inv_cancel₀ hμ, he]
        linear_combination -hs
  have hinner :
      (Real.sqrt (4 * π) : ℂ) * ∑ i ∈ range (2 * n + 1), herglotzTerm n i θ φ μ =
        legGen (Real.cos θ) (-u) v n := by
    rw [Finset.sum_range_two_mul_add_one_eq_sum_add_add, mul_add, Finset.mul_sum, legGen,
      add_comm]
    congr 1
    · simpa using herglotz_positive n 0 θ φ μ
    · rw [← Finset.sum_range_reflect _ n]
      apply Finset.sum_congr rfl
      intro k hk
      have hk0 : k < n := mem_range.mp hk
      have e1 : n - 1 - k = n - (k + 1) := by omega
      have e2 : 2 * n - (n - (k + 1)) = n + (k + 1) := by omega
      rw [e1, e2, mul_add, herglotz_positive n (k + 1),
        herglotz_negative n (k + 1) (by omega)]
      ring
  have hfactor :
      (∑ i ∈ Finset.range (2 * n + 1),
          ((t : ℂ) ^ n * (r : ℂ) ^ n * μ ^ ((i : ℤ) - n) *
              sphericalHarmonic n i (spherePoint θ φ)) /
            (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) *
              ((2 * n - i).factorial : ℝ)) : ℂ)) =
        ((t : ℂ) ^ n * (r : ℂ) ^ n) *
          ∑ i ∈ range (2 * n + 1), herglotzTerm n i θ φ μ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [herglotzTerm]
    ring
  rw [hfactor, mul_left_comm, hinner, ← pow_div_factorial_eq_legGen _ _ _ huv]
  simp only [mul_pow, div_eq_mul_inv]
  ring

private theorem herglotz_exponent (r θ φ : ℝ) (μ : ℂ) :
    (1 / (2 * μ) - μ / 2) * (r * Real.sin θ * Real.cos φ) +
        (-I / (2 * μ) - I * μ / 2) * (r * Real.sin θ * Real.sin φ) +
        (r * Real.cos θ) =
      (r : ℂ) * ((Real.cos θ : ℂ) + (-(μ * Real.sin θ * exp (φ * I))) / 2 +
        (μ⁻¹ * Real.sin θ * exp (-(φ * I))) / 2) := by
  rw [show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · field_simp
    ring

/-- **Herglotz's generating function** (DLMF 14.30.8_5). Let `t`, `r`, `θ`, `φ` be real and
let `μ ≠ 0` be complex. Write `x = spherePoint θ φ`, let `a` be the vector
`(1 / (2μ) - μ / 2, -i / (2μ) - iμ / 2, 1)`, and write `Yₙᵐ` for `sphericalHarmonic n i`,
where `m = i - n`. Then
`exp(t (a ⬝ (r x))) = √(4π) ∑ₙ tⁿ rⁿ ∑_{m = i - n} μᵐ Yₙᵐ(x) / √((2n + 1) (n + m)! (n - m)!)`,
where the inner sum runs over `-n ≤ m ≤ n`, so that `n + m = i` and `n - m = 2n - i`.
The harmonic is evaluated at `spherePoint θ φ`, whose first two coordinates use the signed
value `sin θ`. Therefore the identity holds for every real `θ`, rather than only for
`0 ≤ θ ≤ π` as in the DLMF formula. -/
theorem hasSum_herglotz (t r θ φ : ℝ) {μ : ℂ} (hμ : μ ≠ 0) :
    HasSum
      (fun n : ℕ => (Real.sqrt (4 * π) : ℂ) *
        ∑ i ∈ Finset.range (2 * n + 1),
          ((t : ℂ) ^ n * (r : ℂ) ^ n * μ ^ ((i : ℤ) - n) *
              sphericalHarmonic n i (spherePoint θ φ)) /
            (Real.sqrt ((2 * n + 1) * (i.factorial : ℝ) *
              ((2 * n - i).factorial : ℝ)) : ℂ))
      (Complex.exp ((t : ℂ) *
        ((1 / (2 * μ) - μ / 2) * (r * Real.sin θ * Real.cos φ) +
         (-I / (2 * μ) - I * μ / 2) * (r * Real.sin θ * Real.sin φ) +
         (r * Real.cos θ)))) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) * r * ((Real.cos θ : ℂ) + (-(μ * Real.sin θ * exp (φ * I))) / 2 +
      (μ⁻¹ * Real.sin θ * exp (-(φ * I))) / 2))
  rw [← Complex.exp_eq_exp_ℂ] at hs
  rw [herglotz_exponent r θ φ μ, ← mul_assoc]
  refine hs.congr_fun fun n => ?_
  rw [herglotz_inner n t r θ φ μ hμ, smul_eq_mul]

end TauCeti.SU2
