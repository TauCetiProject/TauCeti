/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic

/-!
# Trace and Frobenius-weight comparison between `paramAddRho` and `lowestKType`

For a signature `s : n → α` and an integer parameter `l : n → ℤ`, the difference between
`TauCeti.paramAddRho l` and `TauCeti.lowestKType s l` is `TauCeti.twoRhoOn l (fun i j ↦ s i = s j)`,
whose entries have absolute value at most `Fintype.card n` (`TauCeti.abs_twoRhoOn_le`). This yields
Frobenius-norm bounds comparing their diagonal traces and gap-weighted quadratic forms.

## Main results

* `TauCeti.norm_trace_diagonal_paramAddRho_sub_lowestKType_le`: trace comparison bound
  `‖(diagonal (paramAddRho l) * Z).trace - (diagonal (lowestKType s l) * Z).trace‖ ≤ n ^ 2 * ‖Z‖`.
* `TauCeti.sum_abs_sub_paramAddRho_mul_norm_sq_le`: quadratic-weight comparison bound
  `∑ i, ∑ j, |paramAddRho l i - paramAddRho l j| * ‖X i j‖ ^ 2 ≤
   ∑ i, ∑ j, |lowestKType s l i - lowestKType s l j| * ‖X i j‖ ^ 2 + 2 * n * ‖X‖ ^ 2`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.norm_trace_paramAddRho_sub_trace_lowestKType_le` and
  `New.DiscreteSeries.gapWeightedNormSq_neg_paramAddRho_le` in
  `src/New/Appendix/DiscreteSeries/GaussianShape.lean`, generalized from `ℂ` / `HCParam` /
  `maxCompactU` to arbitrary `[SeminormedRing R]` and `[SeminormedAddCommGroup E]`.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

/-- The diagonal traces of `Z` against `paramAddRho l` and `lowestKType s l` differ in norm by at
most `(Fintype.card n) ^ 2 * ‖Z‖` (Frobenius norm). -/
theorem norm_trace_diagonal_paramAddRho_sub_lowestKType_le {n α R : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq α] [SeminormedRing R] (s : n → α) (l : n → ℤ)
    (Z : Matrix n n R) :
    ‖(Matrix.diagonal (fun i ↦ (paramAddRho l i : R)) * Z).trace -
        (Matrix.diagonal (fun i ↦ (lowestKType s l i : R)) * Z).trace‖ ≤
      (Fintype.card n : ℝ) ^ 2 * ‖Z‖ := by
  have hdiff :
      (Matrix.diagonal (fun i ↦ (paramAddRho l i : R)) * Z).trace -
          (Matrix.diagonal (fun i ↦ (lowestKType s l i : R)) * Z).trace =
        ∑ i : n, twoRhoOn l (fun a b ↦ s a = s b) i • Z i i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_mul, ← Int.cast_sub, lowestKType_def, sub_sub_cancel, zsmul_eq_mul]
  rw [hdiff]
  calc ‖∑ i : n, twoRhoOn l (fun a b ↦ s a = s b) i • Z i i‖
      ≤ ∑ i : n, ‖twoRhoOn l (fun a b ↦ s a = s b) i • Z i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : n, (Fintype.card n : ℝ) * ‖Z‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hrho : (|twoRhoOn l (fun a b ↦ s a = s b) i| : ℝ) ≤ Fintype.card n := by
          exact_mod_cast abs_twoRhoOn_le l (fun a b ↦ s a = s b) i
        calc ‖twoRhoOn l (fun a b ↦ s a = s b) i • Z i i‖
            ≤ ‖twoRhoOn l (fun a b ↦ s a = s b) i‖ * ‖Z i i‖ := norm_zsmul_le _ _
          _ ≤ (Fintype.card n : ℝ) * ‖Z‖ :=
              mul_le_mul (by simpa [Int.norm_eq_abs] using hrho)
                (Matrix.norm_apply_le_frobenius_norm Z i i) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = (Fintype.card n : ℝ) ^ 2 * ‖Z‖ := by simp [sq, mul_assoc]

/-- Replacing `paramAddRho l` by `lowestKType s l` in the gap-weighted quadratic form
`∑ i, ∑ j, |w i - w j| * ‖X i j‖ ^ 2` decreases the sum by at most
`2 * Fintype.card n * ‖X‖ ^ 2`. -/
theorem sum_abs_sub_paramAddRho_mul_norm_sq_le {n α E : Type*} [Fintype n] [DecidableEq α]
    [SeminormedAddCommGroup E] (s : n → α) (l : n → ℤ) (X : Matrix n n E) :
    ∑ i : n, ∑ j : n, (|paramAddRho l i - paramAddRho l j| : ℝ) * ‖X i j‖ ^ 2 ≤
      ∑ i : n, ∑ j : n, (|lowestKType s l i - lowestKType s l j| : ℝ) * ‖X i j‖ ^ 2 +
        2 * (Fintype.card n : ℝ) * ‖X‖ ^ 2 := by
  have hgap (i j : n) :
      (|paramAddRho l i - paramAddRho l j| : ℝ) ≤
        (|lowestKType s l i - lowestKType s l j| : ℝ) + 2 * (Fintype.card n : ℝ) := by
    have hi := abs_twoRhoOn_le l (fun a b ↦ s a = s b) i
    have hj := abs_twoRhoOn_le l (fun a b ↦ s a = s b) j
    have hint : |paramAddRho l i - paramAddRho l j| ≤
        |lowestKType s l i - lowestKType s l j| + 2 * (Fintype.card n : ℤ) := by
      have hsplit : paramAddRho l i - paramAddRho l j =
          (lowestKType s l i - lowestKType s l j) +
            (twoRhoOn l (fun a b ↦ s a = s b) i - twoRhoOn l (fun a b ↦ s a = s b) j) := by
        rw [lowestKType_def, lowestKType_def]
        ring
      rw [hsplit]
      calc _ ≤ |lowestKType s l i - lowestKType s l j| +
            |twoRhoOn l (fun a b ↦ s a = s b) i - twoRhoOn l (fun a b ↦ s a = s b) j| :=
            abs_add_le _ _
        _ ≤ |lowestKType s l i - lowestKType s l j| +
            (|twoRhoOn l (fun a b ↦ s a = s b) i| + |twoRhoOn l (fun a b ↦ s a = s b) j|) :=
            add_le_add_right (abs_sub _ _) _
        _ ≤ _ := by omega
    exact_mod_cast hint
  calc ∑ i : n, ∑ j : n, (|paramAddRho l i - paramAddRho l j| : ℝ) * ‖X i j‖ ^ 2
      ≤ ∑ i : n, ∑ j : n,
          ((|lowestKType s l i - lowestKType s l j| : ℝ) + 2 * (Fintype.card n : ℝ)) *
            ‖X i j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hgap i j) (sq_nonneg _)
    _ = ∑ i : n, ∑ j : n, (|lowestKType s l i - lowestKType s l j| : ℝ) * ‖X i j‖ ^ 2 +
          2 * (Fintype.card n : ℝ) * ‖X‖ ^ 2 := by
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          Matrix.frobenius_norm_sq_eq_sum_norm_sq]

end TauCeti
