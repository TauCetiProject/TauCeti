/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Complete homogeneous symmetric polynomials at distinct points

For `n ≥ 1` distinct points `b_j` of a field, with the Lagrange weights
`w_j = ∏_{k ≠ j} (b_j - b_k)⁻¹`, the moments `∑_j b_j ^ m w_j` vanish for `m < n - 1`, and for
`m ≥ n - 1` they are the values `h_{m - n + 1}(b)` of the complete homogeneous symmetric
polynomials. In particular `h_k(b) = ∑_j b_j ^ (n - 1 + k) / ∏_{k ≠ j} (b_j - b_k)`.

## Main results

* `TauCeti.mk_sum_pow_mul_nodalWeight`: the generating function of the moments is
  `X ^ (n - 1) ∑ h_k(b) X ^ k`.
* `TauCeti.sum_pow_mul_nodalWeight`: the moments of the Lagrange weights.
* `TauCeti.aeval_hsymm_eq_sum_pow_mul_nodalWeight`: the formula for `h_k(b)`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, §3.
-/

public section

open Finset Lagrange

namespace TauCeti

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]

/-- Reversing the coefficients of `∑_j w_j ∏_{i ≠ j} (X - b_i) = 1`, where `w_j` are the Lagrange
weights of the distinct points `b`, gives `∑_j w_j ∏_{i ≠ j} (1 - b_i X) = X ^ (n - 1)`. -/
private theorem sum_C_nodalWeight_mul_prod_erase [Nonempty σ] {b : σ → K}
    (hb : Function.Injective b) :
    ∑ j, PowerSeries.C (nodalWeight univ b j) *
        ∏ i ∈ univ.erase j, (1 - PowerSeries.C (b i) * PowerSeries.X) =
      PowerSeries.X ^ (Fintype.card σ - 1) := by
  have hterm (j : σ) : (Lagrange.basis univ b j).reflect (Fintype.card σ - 1) =
      Polynomial.C (nodalWeight univ b j) *
        ∏ i ∈ univ.erase j, (1 - Polynomial.C (b i) * Polynomial.X) := by
    have h := Polynomial.reflect_prod (univ.erase j) (fun i ↦ Polynomial.X - Polynomial.C (b i))
      (fun _ ↦ 1) fun i _ ↦ Polynomial.natDegree_X_sub_C_le (b i)
    rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ j), card_univ] at h
    rw [basis_eq_prod_sub_inv_mul_nodal_div (mem_univ j), ← nodal_erase_eq_nodal_div (mem_univ j),
      Polynomial.reflect_C_mul, nodal, h]
    simp [Polynomial.reflect_sub]
  have h : ∑ j, (Lagrange.basis univ b j).reflect (Fintype.card σ - 1) =
      Polynomial.X ^ (Fintype.card σ - 1) := by
    rw [← Polynomial.reflect_one, ← sum_basis hb.injOn univ_nonempty]
    ext
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_reflect]
  have h' := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) h
  simp only [hterm, map_sum, map_mul, map_prod, map_sub, map_one, map_pow] at h'
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    using h'

/-- **The generating function of the moments of the Lagrange weights.** For distinct points `b_j`,
`n ≥ 1` in number, with weights `w_j = ∏_{k ≠ j} (b_j - b_k)⁻¹`,
`∑_m (∑_j b_j ^ m w_j) X ^ m = X ^ (n - 1) ∑_k h_k(b) X ^ k`. -/
theorem mk_sum_pow_mul_nodalWeight (R : Type*) [CommSemiring R] [Algebra R K] [Nonempty σ]
    {b : σ → K} (hb : Function.Injective b) :
    PowerSeries.mk (fun m ↦ ∑ j, b j ^ m * nodalWeight univ b j) =
      PowerSeries.X ^ (Fintype.card σ - 1) *
        PowerSeries.mk fun k ↦ MvPolynomial.aeval b (MvPolynomial.hsymm σ R k) := by
  have hh := mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := R) b
  have hmk : PowerSeries.mk (fun m ↦ ∑ j, b j ^ m * nodalWeight univ b j) =
      ∑ j, PowerSeries.C (nodalWeight univ b j) * PowerSeries.mk fun m ↦ b j ^ m := by
    ext m
    simp [mul_comm]
  -- multiply by `∏ i, (1 - b_i X)`, which is the inverse of the generating function of the `h_k`
  rw [← sum_C_nodalWeight_mul_prod_erase hb, hmk, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_prod_erase univ _ (mem_univ j)] at hh
  have hj := powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (b j)
  linear_combination (PowerSeries.C (nodalWeight univ b j) *
      ∏ i ∈ univ.erase j, (1 - PowerSeries.C (b i) * PowerSeries.X)) *
        (PowerSeries.mk fun k ↦ MvPolynomial.aeval b (MvPolynomial.hsymm σ R k)) * hj -
    PowerSeries.C (nodalWeight univ b j) * (PowerSeries.mk fun m ↦ b j ^ m) * hh

/-- **The moments of the Lagrange weights.** For `n ≥ 1` distinct points `b_j` with the weights
`w_j = ∏_{k ≠ j} (b_j - b_k)⁻¹`, the moment `∑_j b_j ^ m w_j` is `h_{m - (n - 1)}(b)` if
`n - 1 ≤ m`, and `0` otherwise. -/
theorem sum_pow_mul_nodalWeight (R : Type*) [CommSemiring R] [Algebra R K] [Nonempty σ] {b : σ → K}
    (hb : Function.Injective b) (m : ℕ) :
    ∑ j, b j ^ m * nodalWeight univ b j = if Fintype.card σ - 1 ≤ m then
      MvPolynomial.aeval b (MvPolynomial.hsymm σ R (m - (Fintype.card σ - 1))) else 0 := by
  simpa [PowerSeries.coeff_X_pow_mul'] using
    congrArg (PowerSeries.coeff m) (mk_sum_pow_mul_nodalWeight R hb)

/-- **Complete homogeneous symmetric polynomials at distinct points.** For `n ≥ 1` distinct points
`b_j`, `h_k(b) = ∑_j b_j ^ (n - 1 + k) ∏_{i ≠ j} (b_j - b_i)⁻¹`. -/
theorem aeval_hsymm_eq_sum_pow_mul_nodalWeight (R : Type*) [CommSemiring R] [Algebra R K]
    [Nonempty σ] {b : σ → K} (hb : Function.Injective b) (k : ℕ) :
    MvPolynomial.aeval b (MvPolynomial.hsymm σ R k) =
      ∑ j, b j ^ (Fintype.card σ - 1 + k) * nodalWeight univ b j := by
  simp [sum_pow_mul_nodalWeight R hb]

end TauCeti
