/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Weighted quadratic forms for McKay matrices

`weightedQuadraticForm_eq_sum` writes the quadratic form of `a • 1 - M` as a sum over
strictly ordered pairs using a nowhere-zero vector satisfying `M *ᵥ δ = a • δ`.
`quadraticForm_nonneg_of_positive_eigenvector` and `posSemidef_sub_of_positive_eigenvector`
use this identity to give nonnegativity and positive semidefiniteness, respectively.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace TauCeti.McKay

variable {ι K : Type*} [Fintype ι]

/-- For a symmetric matrix `M` and a nowhere-zero vector `δ` with `M *ᵥ δ = a • δ`,
the quadratic form of `a • 1 - M` is the weighted sum of squared differences
of the rescaled coordinates `x i / δ i` over `i < j`. -/
theorem IsSymm.weightedQuadraticForm_eq_sum [LinearOrder ι] [Field K]
    {M : Matrix ι ι K} (hM : M.IsSymm) {a : K} {δ : ι → K}
    (hδ : ∀ i, δ i ≠ 0) (heig : M *ᵥ δ = a • δ) (x : ι → K) :
    x ⬝ᵥ ((a • (1 : Matrix ι ι K) - M) *ᵥ x) =
      ∑ i, ∑ j ∈ univ.filter (i < ·), M i j * δ i * δ j * (x i / δ i - x j / δ j) ^ 2 := by
  let y (i : ι) := x i / δ i
  have hy (i : ι) : y i * δ i = x i := div_mul_cancel₀ _ (hδ i)
  let f (i j : ι) : K := y i * (x i * (M i j * δ j) - δ i * (M i j * x j))
  -- The full row sum here includes the diagonal entry.
  have hrow (i : ι) : ∑ j, M i j * δ j = a * δ i := by
    simpa only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun heig i
  have hpair (i j : ι) : f i j + f j i = M i j * δ i * δ j * (y i - y j) ^ 2 := by
    simp only [f, hM.apply i j, ← hy i, ← hy j]
    ring
  have hsplit (i j : ι) : f i j =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_left hij, ite_eq_right hij.not_gt, add_zero]
    · simp only [lt_irrefl, ite_false, add_zero, f]
      ring
    · rw [ite_eq_right hji.not_gt, ite_eq_left hji, zero_add]
  calc
    _ = ∑ i, ∑ j, f i j := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [f, y, ← mul_sum, sum_sub_distrib, hrow, mulVec, dotProduct, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      field_simp [hδ i]
    _ = ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
      calc
        _ = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hsplit i j
        _ = _ := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun i j ↦ if j < i then f i j else 0)]
          simp_rw [← sum_add_distrib, ite_add_ite, add_zero]
    _ = _ := by
      simp only [sum_filter, hpair, y]

/-- If `M` is symmetric and off-diagonally nonnegative, and `δ` is a strictly positive
vector with `M *ᵥ δ = a • δ`, then the quadratic form of `a • 1 - M` is nonnegative. -/
theorem IsSymm.quadraticForm_nonneg_of_positive_eigenvector
    [dec : DecidableEq ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Matrix ι ι K} (hM : M.IsSymm) (hn : ∀ i j, i ≠ j → 0 ≤ M i j)
    {a : K} {δ : ι → K} (hδ : ∀ i, 0 < δ i) (heig : M *ᵥ δ = a • δ) (x : ι → K) :
    0 ≤ x ⬝ᵥ ((a • (1 : Matrix ι ι K) - M) *ᵥ x) := by
  let e := Fintype.equivFin ι
  let order : LinearOrder ι := LinearOrder.lift' e e.injective
  have hsum : 0 ≤ ∑ i, ∑ j ∈ univ.filter (i < ·),
      M i j * δ i * δ j * (x i / δ i - x j / δ j) ^ 2 := by
    refine sum_nonneg fun i _ ↦ sum_nonneg fun j hj ↦ ?_
    have hij : i < j := (mem_filter.mp hj).2
    exact mul_nonneg (mul_nonneg (mul_nonneg (hn i j hij.ne) (hδ i).le) (hδ j).le) (sq_nonneg _)
  rw [← weightedQuadraticForm_eq_sum hM (fun i ↦ (hδ i).ne') heig x] at hsum
  have hdec : order.toDecidableEq = dec := Subsingleton.elim _ _
  rwa [hdec] at hsum

/-- For a symmetric matrix `M` over an ordered field with trivial star, nonnegative
off-diagonal entries and a strictly positive `δ` with `M *ᵥ δ = a • δ` imply that
`a • 1 - M` is positive semidefinite. -/
theorem IsSymm.posSemidef_sub_of_positive_eigenvector
    [DecidableEq ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]
    {M : Matrix ι ι K} (hM : M.IsSymm) (hn : ∀ i j, i ≠ j → 0 ≤ M i j)
    {a : K} {δ : ι → K} (hδ : ∀ i, 0 < δ i) (heig : M *ᵥ δ = a • δ) :
    (a • (1 : Matrix ι ι K) - M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((isSymm_one.smul a).sub hM)) fun x ↦ ?_
  simpa only [star_trivial] using quadraticForm_nonneg_of_positive_eigenvector hM hn hδ heig x

end TauCeti.McKay
