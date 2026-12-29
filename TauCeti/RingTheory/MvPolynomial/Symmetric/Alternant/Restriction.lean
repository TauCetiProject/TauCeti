/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Restriction of staircase-shifted alternants

Setting the last variable to zero removes the last row and column of the determinant
when the last exponent is zero, and kills it otherwise. This applies to the alternants
in Sekiguchi's operators even when the exponents added to the staircase are unordered.
-/

public section

namespace TauCeti

open MvPolynomial Finset

/-- Restricting the alternant with exponents `a + δ` to the first `N` variables.
The surviving staircase exceeds the smaller staircase by one in each position. -/
theorem aeval_snoc_zero_alternant_add_rev {R : Type*} [CommRing R] {N : ℕ}
    (a : Fin (N + 1) → ℕ) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (alternant (Fin (N + 1)) R fun i ↦ a i + i.rev.val) =
      (0 : MvPolynomial (Fin N) R) ^ a (Fin.last N) * ((∏ i, X i) *
        alternant (Fin N) R fun i ↦ a i.castSucc + i.rev.val) := by
  rw [← aeval_map_algebraMap (MvPolynomial (Fin N) R), map_alternant, aeval_eq_eval,
    eval_alternant, Matrix.det_succ_row _ (Fin.last N), Fin.sum_univ_castSucc]
  -- Only the last column can have a nonzero entry in the last row.
  simp only [Matrix.of_apply, Fin.snoc_last, Fin.rev_castSucc, Fin.val_succ, ← add_assoc,
    pow_succ, mul_zero, zero_mul, sum_const_zero, zero_add, Fin.rev_last, Fin.val_zero,
    add_zero, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, Fin.succAbove_last]
  congr 1
  rw [← pow_one (∏ i : Fin N, (X i : MvPolynomial (Fin N) R)), ← alternant_add_const,
    alternant_def]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.snoc_castSucc, Fin.rev_castSucc,
      Fin.val_succ, add_assoc])

end TauCeti
