/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.Analysis.Matrix.Coherence
public import TauCeti.Statistics.HighDimensional.SparseRecovery.MatchingPursuit

/-!
# Orthogonal matching pursuit under the coherence condition

Let `μ₁` be the `ℓ¹`-coherence function and `μ` the coherence of a real matrix `A` with columns
`a_j`. If the columns are unit vectors and `μ₁(s) + μ₁(s - 1) < 1`, then every run of `s` steps of
orthogonal matching pursuit from the measurements `y = A x` of an `s`-sparse vector `x` passes
through `x`, for every choice among maximally correlated columns. Since `μ₁(s) ≤ s μ`, the
condition `(2s - 1) μ < 1` suffices.

The proof compares correlations at one index. For `z ≠ 0` supported on a set `S` of at most `s`
indices, let `j ∈ S` be an index of an entry of `z` of largest absolute value. Then `|⟪a_j, A z⟫|`
is at least `(‖a_j‖² - μ₁(s - 1)) |z_j|`, while `|⟪a_l, A z⟫| ≤ μ₁(s) |z_j|` for `l ∉ S`. This gives
both hypotheses of the recovery theorem `Finset.exists_le_eq_of_isOMPRun`: `A` is injective on the
vectors supported on `S`, and a column of `S` is more correlated with `A z` than every column
outside `S`.

## Main results

* `Matrix.exists_abs_inner_designCol_lt_of_coherenceFunction`: the comparison of correlations, for
  columns of arbitrary norms.
* `Matrix.exists_le_eq_of_isOMPRun_of_coherenceFunction`: recovery of `s`-sparse vectors in at
  most `s` steps when `μ₁(s) + μ₁(s - 1) < 1`.
* `Matrix.exists_le_eq_of_isOMPRun_of_coherence`: the same when `(2s - 1) μ < 1`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, Theorem 5.14, p. 123.
-/

public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- **The correlation condition from the coherence condition**: let `S` have at most `s` elements
and let `μ₁(s) + μ₁(s - 1) < ‖a_j‖²` for every `j ∈ S`. Then for every `z ≠ 0` supported on `S` some
column of `S` has a nonzero correlation with `A z`, larger in absolute value than that of every
column outside `S`. The columns are not required to be normalized. -/
theorem exists_abs_inner_designCol_lt_of_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ}
    {S : Finset ι} (hS : S.card ≤ s)
    (h : ∀ j ∈ S, A.coherenceFunction s + A.coherenceFunction (s - 1) < ‖A.designCol j‖ ^ 2)
    {z : EuclideanSpace ℝ ι} (hz : ∀ l ∉ S, z l = 0) (hz0 : z ≠ 0) :
    ∃ j ∈ S, ⟪A.designCol j, toEuclideanLin A z⟫ ≠ 0 ∧
      ∀ l ∉ S, |⟪A.designCol l, toEuclideanLin A z⟫| < |⟪A.designCol j, toEuclideanLin A z⟫| := by
  classical
  have hne : S.Nonempty := by
    by_contra hS0
    rw [not_nonempty_iff_eq_empty] at hS0
    subst hS0
    exact hz0 (PiLp.ext fun l ↦ hz l (notMem_empty l))
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image (fun i ↦ |z i|) hne
  have hzj : 0 < |z j| := by
    refine abs_pos.2 fun hj0 ↦ hz0 (PiLp.ext fun l ↦ ?_)
    by_cases hl : l ∈ S
    · exact abs_nonpos_iff.1 ((hmax l hl).trans_eq (by rw [hj0, abs_zero]))
    · exact hz l hl
  have hsum (l : ι) : ⟪A.designCol l, toEuclideanLin A z⟫ =
      ∑ i ∈ S, ⟪A.designCol l, A.designCol i⟫ * z i := by
    rw [inner_toEuclideanLin_eq_sum, sum_subset (subset_univ S) fun i _ hi ↦ by
      rw [hz i hi, mul_zero]]
    exact sum_congr rfl fun i _ ↦ by rw [← inner_designCol, real_inner_comm]
  -- Columns other than `a_l` contribute at most `μ₁(t) |z_j|` to the correlation with `a_l`.
  have hbound {t : ℕ} {l : ι} {T : Finset ι} (hTS : T ⊆ S) (hl : l ∉ T) (hT : T.card ≤ t) :
      |∑ i ∈ T, ⟪A.designCol l, A.designCol i⟫ * z i| ≤ A.coherenceFunction t * |z j| := calc
    _ ≤ ∑ i ∈ T, ‖⟪A.designCol l, A.designCol i⟫‖ * |z j| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
        rw [abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hmax i (hTS hi)) (abs_nonneg _)
    _ ≤ _ := by
        rw [← sum_mul]
        gcongr
        exact A.sum_norm_inner_designCol_le_coherenceFunction hl hT
  have hlow : A.coherenceFunction s * |z j| < |⟪A.designCol j, toEuclideanLin A z⟫| := by
    have herase := hbound (erase_subset j S) (notMem_erase j S) (t := s - 1)
      (by rw [card_erase_of_mem hj]; lia)
    rw [hsum, ← add_sum_erase _ _ hj, real_inner_self_eq_norm_sq]
    have htri := abs_sub_abs_le_abs_add (‖A.designCol j‖ ^ 2 * z j)
      (∑ i ∈ S.erase j, ⟪A.designCol j, A.designCol i⟫ * z i)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖A.designCol j‖)] at htri
    linarith [mul_lt_mul_of_pos_right (h j hj) hzj]
  refine ⟨j, hj, abs_pos.1 (lt_of_le_of_lt ?_ hlow), fun l hl ↦ lt_of_le_of_lt ?_ hlow⟩
  · exact mul_nonneg (A.coherenceFunction_nonneg s) hzj.le
  · exact hsum l ▸ hbound Subset.rfl hl hS

/-- **Orthogonal matching pursuit under the coherence condition** (Foucart–Rauhut, Theorem 5.14):
if the columns of `A` are unit vectors and `μ₁(s) + μ₁(s - 1) < 1`, then every run of `s` steps of
orthogonal matching pursuit from the measurements `A x` of an `s`-sparse vector `x` passes
through `x`. -/
theorem exists_le_eq_of_isOMPRun_of_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1)
    (hμ : A.coherenceFunction s + A.coherenceFunction (s - 1) < 1)
    (x : EuclideanSpace ℝ ι) (hx : hammingNorm (WithLp.ofLp x) ≤ s)
    {T : ℕ → Finset ι} {xs : ℕ → EuclideanSpace ℝ ι}
    (hrun : IsOMPRun A (toEuclideanLin A x) s T xs) :
    ∃ k ≤ s, xs k = x := by
  -- `hammingNorm x` is by definition the number of elements of the support `S` of `x`.
  set S : Finset ι := {j | x j ≠ 0}
  have hS : S.card ≤ s := hx
  have key {z : EuclideanSpace ℝ ι} (hz : ∀ l ∉ S, z l = 0) (hz0 : z ≠ 0) :=
    exists_abs_inner_designCol_lt_of_coherenceFunction hS
      (fun j _ ↦ by rwa [hcol j, one_pow]) hz hz0
  obtain ⟨k, hk, hkx⟩ := S.exists_le_eq_of_isOMPRun (A := A) (fun z hz hAz ↦ by
      by_contra hz0
      obtain ⟨j, -, hj, -⟩ := key hz hz0
      exact hj (by rw [hAz, inner_zero_right]))
    (fun z hz hAz l hl ↦ by
      obtain ⟨j, hj, -, hlt⟩ := key hz fun hz0 ↦ hAz (by rw [hz0, map_zero])
      exact ⟨j, hj, hlt l hl⟩)
    x (fun l hl ↦ by simpa [S] using hl) (hrun.mono hS)
  exact ⟨k, hk.trans hS, hkx⟩

/-- Orthogonal matching pursuit under a bound on the coherence `μ`: if the columns of `A` are unit
vectors and `(2s - 1) μ < 1`, then every run of `s` steps of orthogonal matching pursuit from the
measurements `A x` of an `s`-sparse vector `x` passes through `x`. -/
theorem exists_le_eq_of_isOMPRun_of_coherence {A : Matrix m ι ℝ} {s : ℕ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1) (hμ : (2 * s - 1) * A.coherence < 1)
    (x : EuclideanSpace ℝ ι) (hx : hammingNorm (WithLp.ofLp x) ≤ s)
    {T : ℕ → Finset ι} {xs : ℕ → EuclideanSpace ℝ ι}
    (hrun : IsOMPRun A (toEuclideanLin A x) s T xs) :
    ∃ k ≤ s, xs k = x := by
  refine exists_le_eq_of_isOMPRun_of_coherenceFunction hcol ?_ x hx hrun
  cases s with
  | zero => simp
  | succ s =>
    have h₁ := A.coherenceFunction_le_mul_coherence (s + 1)
    have h₂ := A.coherenceFunction_le_mul_coherence s
    rw [Nat.add_sub_cancel]
    push_cast at hμ h₁
    linarith

end Matrix
