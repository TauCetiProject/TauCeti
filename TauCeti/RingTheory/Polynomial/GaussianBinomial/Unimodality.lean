/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

import TauCeti.Combinatorics.Young.BoxLattice.Operators
import TauCeti.Combinatorics.Young.BoxLattice.RankGeneratingFunction

/-!
# Sylvester's theorem for Gaussian polynomials

For `k ≤ n`, the Gaussian polynomial `[n k]` has degree `k * (n - k)` and symmetric,
unimodal coefficients. Its coefficients are the rank numbers of Young's lattice in a
`k × (n - k)` rectangle, a Peck order. For `n < k` the polynomial is zero, so the same
formulas hold with natural degree zero.

## References

* J. J. Sylvester, *Proof of the hitherto undemonstrated fundamental theorem of invariants*,
  Philos. Mag. 5 (1878), 178–188, for the unimodality theorem.
* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Corollary 6.10 and the subsequent remark, for the argument using Young's lattice.
-/

public section

namespace TauCeti

open Polynomial YoungBox

/-- The natural degree of `[n k]` is the area of a `k × (n - k)` rectangle. -/
@[simp]
theorem natDegree_gaussianPoly (n k : ℕ) :
    (gaussianPoly n k).natDegree = k * (n - k) := by
  rcases le_or_gt k n with h | h
  · have hrank := card_filter_grade_eq_coeff_gaussianPoly k (n - k)
    rw [Nat.add_sub_of_le h] at hrank
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      rw [← hrank]
      exact (isPeck k (n - k)).card_filter_grade_eq_eq_zero hj
    · rw [← hrank]
      exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ ⊤, grade_top⟩)
  · simp [h, Nat.sub_eq_zero_of_le h.le]

/-- The coefficients of `[n k]` at complementary indices in `0, …, k * (n - k)` agree. -/
theorem coeff_gaussianPoly_symm {n k j : ℕ} (hj : j ≤ k * (n - k)) :
    (gaussianPoly n k).coeff j = (gaussianPoly n k).coeff (k * (n - k) - j) := by
  rcases le_or_gt k n with h | h
  · simpa only [card_filter_grade_eq_coeff_gaussianPoly, Nat.add_sub_of_le h] using
      ((isPeck k (n - k)).rank_symmetric hj).symm
  · simp [h]

/-- **Sylvester's theorem.** The coefficients of `[n k]` are nondecreasing up to and
including the middle index `k * (n - k) / 2`. -/
theorem monotoneOn_coeff_gaussianPoly (n k : ℕ) :
    MonotoneOn (gaussianPoly n k).coeff (Set.Iic (k * (n - k) / 2)) := by
  rcases le_or_gt k n with h | h
  · simpa only [card_filter_grade_eq_coeff_gaussianPoly, Nat.add_sub_of_le h] using
      (isPeck k (n - k)).rank_unimodal
  · simp [h, Pi.zero_def, monotoneOn_const]

end TauCeti
