/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Coherence
public import TauCeti.Statistics.HighDimensional.SparseRecovery.StableNullspace

/-!
# Basis pursuit under the coherence condition

Let `μ₁` be the `ℓ¹`-coherence function of a real matrix `A` with columns `a_j`. If
`μ₁(s) + μ₁(s - 1) < ‖a_j‖²` for every `j` in a set `S` of at most `s` columns, then `A` has the
restricted nullspace property with respect to `S`. For unit columns the condition reads
`μ₁(s) + μ₁(s - 1) < 1`, and it makes every `s`-sparse vector `x` the unique basis pursuit
solution for its measurements `y = A x`.

The argument expands `⟪a_i, A v⟫ = 0` for `v` in the kernel and `i ∈ S`, which bounds
`‖a_i‖² |v_i|` by a weighted sum of the other entries of `v`, and sums over `i ∈ S`: an entry
`v_j` is counted with total weight at most `μ₁(s - 1)` if `j ∈ S`, and at most `μ₁(s)` if not.
For unit columns this is the stable null space property with the explicit constant
`μ₁(s) / (1 - μ₁(s - 1))`.

## Main results

* `Matrix.sum_norm_designCol_sq_mul_abs_le_coherenceFunction`: for a kernel vector `v` and a set
  `S` of at most `s` indices, `∑_{i ∈ S} ‖a_i‖² |v_i| ≤ μ₁(s - 1) ‖v_S‖₁ + μ₁(s) ‖v_{Sᶜ}‖₁`.
* `Matrix.one_sub_coherenceFunction_mul_restrictedL1Norm_le`,
  `Matrix.hasStableNullspace_of_coherenceFunction`: for unit columns,
  `(1 - μ₁(s - 1)) ‖v_S‖₁ ≤ μ₁(s) ‖v_{Sᶜ}‖₁`, which is the stable null space property with
  constant `μ₁(s) / (1 - μ₁(s - 1))` when `μ₁(s - 1) < 1`.
* `Matrix.hasRestrictedNullspace_of_coherenceFunction`: the restricted nullspace property from the
  coherence condition, for columns of arbitrary norms.
* `Matrix.isBasisPursuitSolution_iff_of_coherenceFunction`: exact recovery of `s`-sparse vectors
  by basis pursuit, for unit columns.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, Theorem 5.15, p. 124.
-/

public section

noncomputable section

open Finset EuclideanSpace
open scoped RealInnerProductSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- For `v` in the kernel of `A`, the entry `v_i` weighted by `‖a_i‖²` is at most the sum of the
other entries weighted by the correlations of their columns with `a_i`. -/
private theorem norm_designCol_sq_mul_abs_le {A : Matrix m ι ℝ} {v : EuclideanSpace ℝ ι}
    (hv : toEuclideanLin A v = 0) (i : ι) :
    ‖A.designCol i‖ ^ 2 * |v i| ≤
      ∑ j ∈ univ.erase i, ‖⟪A.designCol j, A.designCol i⟫‖ * |v j| := by
  classical
  have h : ∑ j, ⟪A.designCol j, A.designCol i⟫ * v j = 0 := by
    simp_rw [inner_designCol]
    rw [← inner_toEuclideanLin_eq_sum, hv, inner_zero_right]
  rw [← add_sum_erase _ _ (mem_univ i), real_inner_self_eq_norm_sq] at h
  calc ‖A.designCol i‖ ^ 2 * |v i| = |‖A.designCol i‖ ^ 2 * v i| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖A.designCol i‖)]
    _ = |∑ j ∈ univ.erase i, ⟪A.designCol j, A.designCol i⟫ * v j| := by
        rw [eq_neg_of_add_eq_zero_left h, abs_neg]
    _ ≤ ∑ j ∈ univ.erase i, |⟪A.designCol j, A.designCol i⟫ * v j| := abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_mul, Real.norm_eq_abs]

/-- For `v` in the kernel of `A` and a set `S` of at most `s` indices, the entries of `v` on `S`
weighted by the squared column norms satisfy
`∑_{i ∈ S} ‖a_i‖² |v_i| ≤ μ₁(s - 1) ‖v_S‖₁ + μ₁(s) ‖v_{Sᶜ}‖₁`. -/
theorem sum_norm_designCol_sq_mul_abs_le_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ}
    {S : Finset ι} (hS : S.card ≤ s) {v : EuclideanSpace ℝ ι} (hv : toEuclideanLin A v = 0) :
    ∑ i ∈ S, ‖A.designCol i‖ ^ 2 * |v i| ≤
      A.coherenceFunction (s - 1) * v.restrictedL1Norm S +
        A.coherenceFunction s * v.restrictedL1Norm Sᶜ := by
  set w : ι → ι → ℝ := fun j i ↦ ‖⟪A.designCol j, A.designCol i⟫‖
  -- An entry outside `S` has total weight at most `μ₁(s)`, an entry in `S` at most `μ₁(s - 1)`.
  have hout : ∀ j ∈ Sᶜ, ∑ i ∈ S, w j i ≤ A.coherenceFunction s := fun j hj ↦
    A.sum_norm_inner_designCol_le_coherenceFunction (mem_compl.1 hj) hS
  have hin : ∀ j ∈ S, ∑ i ∈ S.erase j, w j i ≤ A.coherenceFunction (s - 1) := fun j hj ↦
    A.sum_norm_inner_designCol_le_coherenceFunction (notMem_erase j S)
      (by rw [card_erase_of_mem hj]; lia)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ univ.erase i, w j i * |v j| :=
        sum_le_sum fun i _ ↦ norm_designCol_sq_mul_abs_le hv i
    _ = ∑ j, ∑ i ∈ S.erase j, w j i * |v j| :=
        sum_comm' fun i j ↦ by simp only [mem_erase, mem_univ]; tauto
    _ = ∑ j ∈ S, (∑ i ∈ S.erase j, w j i) * |v j| + ∑ j ∈ Sᶜ, (∑ i ∈ S, w j i) * |v j| := by
        simp_rw [← sum_mul]
        rw [← sum_add_sum_compl S]
        congr 1
        exact sum_congr rfl fun j hj ↦ by rw [erase_eq_of_notMem (mem_compl.1 hj)]
    _ ≤ _ := by
        rw [restrictedL1Norm_def, restrictedL1Norm_def, mul_sum, mul_sum]
        gcongr with j hj j hj
        exacts [hin j hj, hout j hj]

/-- For a kernel vector `v` of `A` and a set `S` of at most `s` unit columns,
`(1 - μ₁(s - 1)) ‖v_S‖₁ ≤ μ₁(s) ‖v_{Sᶜ}‖₁`. -/
theorem one_sub_coherenceFunction_mul_restrictedL1Norm_le {A : Matrix m ι ℝ} {s : ℕ}
    {S : Finset ι} (hcol : ∀ j ∈ S, ‖A.designCol j‖ = 1) (hS : S.card ≤ s)
    {v : EuclideanSpace ℝ ι} (hv : toEuclideanLin A v = 0) :
    (1 - A.coherenceFunction (s - 1)) * v.restrictedL1Norm S ≤
      A.coherenceFunction s * v.restrictedL1Norm Sᶜ := by
  have h1 : ∑ i ∈ S, ‖A.designCol i‖ ^ 2 * |v i| = v.restrictedL1Norm S := by
    rw [restrictedL1Norm_def]
    exact sum_congr rfl fun i hi ↦ by rw [hcol i hi, one_pow, one_mul]
  linarith [sum_norm_designCol_sq_mul_abs_le_coherenceFunction hS hv]

/-- For a set `S` of at most `s` unit columns with `μ₁(s - 1) < 1`, `A` has the stable null
space property for `S` with constant `μ₁(s) / (1 - μ₁(s - 1))`. -/
theorem hasStableNullspace_of_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ} {S : Finset ι}
    (hcol : ∀ j ∈ S, ‖A.designCol j‖ = 1) (hS : S.card ≤ s)
    (hμ : A.coherenceFunction (s - 1) < 1) :
    A.HasStableNullspace S (A.coherenceFunction s / (1 - A.coherenceFunction (s - 1))) :=
  (hasStableNullspace_def _ _ _).2 fun v hv ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hμ), mul_comm]
    exact one_sub_coherenceFunction_mul_restrictedL1Norm_le hcol hS hv

/-- **The nullspace property from the coherence condition**: if `S` has at most `s` elements and
`μ₁(s) + μ₁(s - 1) < ‖a_j‖²` for every `j ∈ S`, then `A` has the restricted nullspace property
with respect to `S`. The columns are not required to be normalized. -/
theorem hasRestrictedNullspace_of_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ} {S : Finset ι}
    (hS : S.card ≤ s)
    (h : ∀ j ∈ S, A.coherenceFunction s + A.coherenceFunction (s - 1) < ‖A.designCol j‖ ^ 2) :
    A.HasRestrictedNullspace S := by
  rw [hasRestrictedNullspace_def]
  intro v hv hcone
  have hsum := sum_norm_designCol_sq_mul_abs_le_coherenceFunction hS hv
  -- On the cone the two terms combine, and the strict inequality makes `v` vanish on `S`.
  have hle : ∑ i ∈ S, ‖A.designCol i‖ ^ 2 * |v i| ≤
      ∑ i ∈ S, (A.coherenceFunction s + A.coherenceFunction (s - 1)) * |v i| := by
    rw [← mul_sum, ← restrictedL1Norm_def]
    linarith [mul_le_mul_of_nonneg_left hcone (A.coherenceFunction_nonneg s)]
  have hzero : v.restrictedL1Norm S = 0 := by
    refine restrictedL1Norm_eq_zero_iff.2 fun i hi ↦ ?_
    by_contra hvi
    exact hle.not_gt <| sum_lt_sum (fun j hj ↦ by gcongr; exact (h j hj).le)
      ⟨i, hi, mul_lt_mul_of_pos_right (h i hi) (abs_pos.2 hvi)⟩
  by_contra hne
  exact (restrictedL1Norm_pos_of_compl_le hne (by rwa [one_mul])).ne' hzero

/-- **Basis pursuit under the coherence condition** (Foucart–Rauhut, Theorem 5.15): if the columns
of `A` are unit vectors and `μ₁(s) + μ₁(s - 1) < 1`, then every `s`-sparse vector `x` is the unique
basis pursuit solution for its measurements `A x`. -/
theorem isBasisPursuitSolution_iff_of_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1)
    (hμ : A.coherenceFunction s + A.coherenceFunction (s - 1) < 1)
    (x : EuclideanSpace ℝ ι) (hx : hammingNorm (WithLp.ofLp x) ≤ s) (b : EuclideanSpace ℝ ι) :
    A.IsBasisPursuitSolution (toEuclideanLin A x) b ↔ b = x :=
  -- `hammingNorm x` is by definition the number of indices `j` with `x j ≠ 0`.
  (A.hasRestrictedNullspace_iff_basisPursuit {j | x j ≠ 0}).1
    (hasRestrictedNullspace_of_coherenceFunction hx fun j _ ↦ by rwa [hcol j, one_pow])
    x (fun j hj ↦ by simpa using hj) b

end Matrix
