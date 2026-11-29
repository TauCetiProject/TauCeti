/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Analysis.Polynomial.L1Norm

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Polynomial.CoeffBound

/-!
# Coefficient length of cyclotomic polynomials

`TauCeti.l1Norm_cyclotomic_le_two_pow_totient` bounds the coefficient length by
`2 ^ φ(n)`. It uses Mathlib's `Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots`
and Tau Ceti's `Polynomial.l1Norm_prod_X_sub_C_le` over `ℂ`, then compares coefficients
via `Polynomial.map_cyclotomic_int`.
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

end TauCeti
