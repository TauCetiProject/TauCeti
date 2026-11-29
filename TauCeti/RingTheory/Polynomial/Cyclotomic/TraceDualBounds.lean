/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand
public import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.Analysis.Polynomial.CoeffBound

/-!
# Bounds for cyclotomic trace-dual coefficients

When the level is enlarged without introducing new primes, its cyclotomic polynomial is an
expansion of the base polynomial and retains its coefficient length.
`TauCeti.norm_coeff_cyclotomic_mul_divByMonic_X_sub_C_le` bounds the quotient coefficients using
that length.
`TauCeti.norm_mul_coeff_cyclotomic_mul_divByMonic_X_sub_C_div_eval_derivative_le` accounts
for the derivative in the denominator of the trace-dual basis, using
`TauCeti.norm_eval_derivative_cyclotomic_mul`.
`TauCeti.l1Norm_cyclotomic_le_two_pow_totient` gives a coarser bound on the base length
using Mathlib's factorization over primitive roots.

The trace-dual application follows `New.Parameters.norm_phi_coeff_cyclotomicQuotient_le` in
`grh/src/New/Derivatives/Vacuum/ShortVectors.lean` of
lsernau/grh-lean at revision `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace TauCeti

/-- The coefficient l¹-norm of the cyclotomic polynomial of level `n` is at most
`2 ^ φ(n)` over any seminormed ring with `‖1‖ ≤ 1`. -/
theorem l1Norm_cyclotomic_le_two_pow_totient (n : ℕ) (R : Type*) [SeminormedRing R]
    (hR : ‖(1 : R)‖ ≤ 1) : (cyclotomic n R).l1Norm ≤ (2 : ℝ) ^ n.totient := by
  have hComplex : (cyclotomic n ℂ).l1Norm ≤ (2 : ℝ) ^ n.totient := by
    obtain rfl | hn := eq_or_ne n 0
    · simp
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn),
      ← Complex.card_primitiveRoots n, ← Finset.prod_const]
    exact (l1Norm_prod_X_sub_C_le _ id (M := fun _ ↦ 1) fun w hw ↦
      ((mem_primitiveRoots hn.bot_lt).mp hw).norm'_eq_one hn |>.le).trans_eq (by norm_num)
  have hLength : (cyclotomic n R).l1Norm ≤ (cyclotomic n ℂ).l1Norm := by
    simp only [← map_cyclotomic_int n R, ← map_cyclotomic_int n ℂ,
      l1Norm_eq_sum_of_support_subset _ (support_map_subset _ _), coeff_map,
      Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← zsmul_one]
    exact (norm_zsmul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hR)
  exact hLength.trans hComplex

/-- At a cyclotomic level `n * m` with no new prime divisors, the coefficients after division
by `X - C z` for `‖z‖ ≤ 1` are bounded in norm by the coefficient length at level `n`. -/
theorem norm_coeff_cyclotomic_mul_divByMonic_X_sub_C_le {R : Type*} [SeminormedCommRing R]
    {n m : ℕ} (h : m.primeFactors ⊆ n.primeFactors) {z : R} (hz : ‖z‖ ≤ 1) (i : ℕ) :
    ‖(cyclotomic (n * m) R /ₘ (X - C z)).coeff i‖ ≤ (cyclotomic n R).l1Norm := by
  obtain rfl | hm := eq_or_ne m 0
  · rw [mul_zero, cyclotomic_zero, coeff_divByMonic_X_sub_C, natDegree_one]
    simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_succ i), Finset.sum_empty, norm_zero]
    exact (cyclotomic n R).l1Norm_nonneg
  rw [← cyclotomic_expand_eq_cyclotomic_of_primeFactors_subset R hm h,
    ← l1Norm_expand (cyclotomic n R) hm.bot_lt]
  exact norm_coeff_divByMonic_X_sub_C_le_l1Norm _ hz i

/-- For `‖z‖ = 1`, bound the scaled quotient coefficient divided by the derivative at
level `n * m`. The numerator is bounded by `‖a‖ * (cyclotomic n ℂ).l1Norm`, and the
denominator retains the factor `m` from the derivative. If `z` is a primitive root of
positive order `n * m` and `i < (n * m).totient`, this is the scaled trace-dual coefficient. -/
theorem norm_mul_coeff_cyclotomic_mul_divByMonic_X_sub_C_div_eval_derivative_le
    {n m : ℕ} (h : m.primeFactors ⊆ n.primeFactors) {z : ℂ} (hz : ‖z‖ = 1) (a : ℂ) (i : ℕ) :
    ‖a * (cyclotomic (n * m) ℂ /ₘ (X - C z)).coeff i /
        (cyclotomic (n * m) ℂ).derivative.eval z‖ ≤
      ‖a‖ * (cyclotomic n ℂ).l1Norm / (m * ‖(cyclotomic n ℂ).derivative.eval (z ^ m)‖) := by
  rw [norm_div, norm_mul, TauCeti.norm_eval_derivative_cyclotomic_mul h hz]
  gcongr
  exact norm_coeff_cyclotomic_mul_divByMonic_X_sub_C_le h hz.le i

end TauCeti
