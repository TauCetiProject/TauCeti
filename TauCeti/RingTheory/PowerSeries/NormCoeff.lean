/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Coefficient norms of products and positive powers of formal power series

The sum of the norms of the coefficients of degree less than `N` is submultiplicative
(`PowerSeries.sum_range_norm_coeff_mul_le`), and so is bounded on finite products by the product of
the corresponding sums (`PowerSeries.sum_range_norm_coeff_prod_le`), up to a factor `‖1‖`.

Let `f` be a power series over a seminormed ring with zero constant coefficient.
If `‖coeff k f‖ ≤ s ^ k` for every `k`, then `PowerSeries.sum_range_norm_coeff_pow_succ_le`
bounds the sum of the norms of the degree-`n` coefficients of `f` through `f ^ n` by
`(2 * s) ^ n`. Higher powers vanish in degree `n`. This gives a geometric majorant
for expansions in positive powers of `f`, without assuming commutativity or `‖1‖ = 1`.
-/

public section

namespace PowerSeries

open Finset

/-- The sum of the norms of the coefficients of degree less than `N` is submultiplicative. -/
theorem sum_range_norm_coeff_mul_le {R : Type*} [SeminormedRing R] (f g : R⟦X⟧) (N : ℕ) :
    ∑ k ∈ range N, ‖coeff k (f * g)‖ ≤
      (∑ k ∈ range N, ‖coeff k f‖) * ∑ k ∈ range N, ‖coeff k g‖ :=
  calc ∑ k ∈ range N, ‖coeff k (f * g)‖
      ≤ ∑ k ∈ range N, ∑ p ∈ antidiagonal k, ‖coeff p.1 f‖ * ‖coeff p.2 g‖ :=
        sum_le_sum fun k _ ↦ by
          rw [coeff_mul]
          exact norm_sum_le_of_le _ fun p _ ↦ norm_mul_le _ _
    _ = ∑ i ∈ range N, ∑ j ∈ range (N - i), ‖coeff i f‖ * ‖coeff j g‖ :=
        Finset.Nat.sum_range_sum_antidiagonal (fun i j ↦ ‖coeff i f‖ * ‖coeff j g‖) N
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N, ‖coeff i f‖ * ‖coeff j g‖ :=
        sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg (range_mono (N.sub_le i))
          fun _ _ _ ↦ by positivity
    _ = _ := (sum_mul_sum _ _ _ _).symm

/-- The sum of the norms of the coefficients of degree less than `N` of a finite product is at most
the product of the corresponding sums for the factors, times `‖1‖`. -/
theorem sum_range_norm_coeff_prod_le {R ι : Type*} [SeminormedCommRing R] (s : Finset ι)
    (f : ι → R⟦X⟧) (N : ℕ) :
    ∑ k ∈ range N, ‖coeff k (∏ i ∈ s, f i)‖ ≤
      ‖(1 : R)‖ * ∏ i ∈ s, ∑ k ∈ range N, ‖coeff k (f i)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, mul_one, coeff_one, apply_ite norm, norm_zero, sum_ite_eq']
    split_ifs <;> simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, mul_left_comm]
    exact (sum_range_norm_coeff_mul_le _ _ N).trans (by gcongr)

/-- If the constant coefficient vanishes and the coefficient norms are bounded by `s ^ k`,
the norms of the degree-`n` coefficients of the first `n` positive powers sum to at most
`(2 * s) ^ n`. -/
theorem sum_range_norm_coeff_pow_succ_le {R : Type*} [SeminormedRing R] {f : R⟦X⟧}
    (hf0 : constantCoeff f = 0) {s : ℝ} (hf : ∀ k, ‖coeff k f‖ ≤ s ^ k) (n : ℕ) :
    ∑ j ∈ range n, ‖coeff n (f ^ (j + 1))‖ ≤ (2 * s) ^ n := by
  induction n using Nat.case_strong_induction_on with
  | zero => simp
  | succ n ih =>
    -- Separate the first power from the convolution for the remaining powers.
    have hconv : (2 * s) ^ (n + 1) =
        (∑ k ∈ range (n + 1), (2 * s) ^ k * s ^ (n + 1 - k)) + s ^ (n + 1) := by
      rw [two_mul]
      refine (geom_sum₂_mul_add s s (n + 1)).symm.trans ?_
      rw [Nat.add_sub_cancel, sum_mul, add_left_inj]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_comm (mem_range_succ_iff.mp hk), pow_succ, mul_assoc]
    rw [sum_range_succ', zero_add, pow_one, hconv]
    refine add_le_add ?_ (hf _)
    calc
      _ ≤ ∑ j ∈ range n, ∑ k ∈ range (n + 1),
          ‖coeff k (f ^ (j + 1))‖ * s ^ (n + 1 - k) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [pow_succ, coeff_mul_of_constantCoeff_eq_zero_right _ hf0]
        exact norm_sum_le_of_le _ fun k _ ↦ norm_mul_le_of_le le_rfl (hf _)
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun k hk ↦ ?_
        have hkn := mem_range_succ_iff.mp hk
        -- In degree k the terms with j ≥ k vanish, leaving exactly the earlier row.
        rw [← sum_mul, ← sum_subset (range_mono hkn)]
        · exact mul_le_mul_of_nonneg_right (ih k hkn) ((norm_nonneg _).trans (hf _))
        · intro j _ hj
          simp only [mem_range, not_lt] at hj
          rw [coeff_pow_eq_zero_of_lt hf0 (Nat.lt_succ_of_le hj), norm_zero]

end PowerSeries
