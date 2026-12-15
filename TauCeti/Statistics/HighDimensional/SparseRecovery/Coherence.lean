/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Coherence
public import TauCeti.Statistics.HighDimensional.SparseRecovery.MatchingPursuit
public import TauCeti.Statistics.HighDimensional.SparseRecovery.StableNullspace

/-!
# Sparse recovery under the coherence condition

For a matrix `A : Matrix m ι ℝ` with unit columns `a_j`, write `μ₁(s)` for its `ℓ¹`-coherence
function `Matrix.coherenceFunction A s`. The *coherence condition* of order `s` is
`μ₁(s) + μ₁(s - 1) < 1`. It is a deterministic, checkable condition on `A` under which both
greedy and convex sparse recovery succeed: every `s`-sparse vector `x` is reached by every run
of `s` steps of orthogonal matching pursuit from `y = A x`, and is the unique basis pursuit
solution for `y = A x`.

Both proofs rest on the expansion `⟪a_i, A v⟫ = v_i + ∑_{j ≠ i} v_j ⟪a_i, a_j⟫` for a unit
column `a_i`, in which the off-diagonal sum is controlled by `μ₁`.

* For orthogonal matching pursuit, let `z ≠ 0` be supported on a set `S` of at most `s`
  indices and `i ∈ S` an index of a largest entry `|z_i|`. Then
  `|⟪a_i, A z⟫| ≥ (1 - μ₁(s - 1)) |z_i| > μ₁(s) |z_i| ≥ |⟪a_l, A z⟫|` for every `l ∉ S`. This is
  the recovery condition of `Finset.exists_le_eq_of_isOMPRun`, together with injectivity of `A`
  on vectors supported on `S`.
* For basis pursuit, summing the expansion over `i ∈ S` for a kernel vector `v` gives
  `(1 - μ₁(s - 1)) ‖v_S‖₁ ≤ μ₁(s) ‖v_{Sᶜ}‖₁`: the stable null space property with constant
  `ρ = μ₁(s) / (1 - μ₁(s - 1))`, which is `< 1` under the coherence condition.

## Main results

* `Matrix.one_sub_coherenceFunction_mul_restrictedL1Norm_le`: for a kernel vector `v` and a set
  `S` of at most `s` unit columns, `(1 - μ₁(s - 1)) ‖v_S‖₁ ≤ μ₁(s) ‖v_{Sᶜ}‖₁`.
* `Matrix.hasStableNullspace_of_coherenceFunction`: hence the stable null space property for `S`
  with constant `μ₁(s) / (1 - μ₁(s - 1))` when `μ₁(s - 1) < 1`.
* `Matrix.hasRestrictedNullspace_of_coherenceFunction`: the null space property for `S` under
  the coherence condition.
* `Matrix.exists_le_eq_of_isOMPRun_of_coherenceFunction`: under the coherence condition, every
  run of `s` steps of orthogonal matching pursuit from `y = A x`, `x` `s`-sparse, passes through
  `x` (Foucart–Rauhut, Theorem 5.14).
* `Matrix.isBasisPursuitSolution_iff_of_coherenceFunction`: under the coherence condition, every
  `s`-sparse `x` is the unique basis pursuit solution for `y = A x` (Foucart–Rauhut,
  Theorem 5.15).

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, Theorems 5.14 and 5.15, pp. 123–124.
* J. A. Tropp, *Greed is good: algorithmic results for sparse approximation*, IEEE Transactions
  on Information Theory 50 (2004), 2231–2242.
-/

public section

noncomputable section

open Finset EuclideanSpace
open scoped RealInnerProductSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-! ### Estimates from the coherence function -/

omit [DecidableEq ι] in
/-- If `|z_j| ≤ c` on a set `T` of at most `s` indices not containing `i`, then
`|∑_{j ∈ T} z_j ⟪a_i, a_j⟫| ≤ μ₁(s) c`. -/
private theorem abs_sum_mul_inner_designCol_le (A : Matrix m ι ℝ) {s : ℕ} {i : ι}
    {T : Finset ι} (hi : i ∉ T) (hT : #T ≤ s) {z : EuclideanSpace ℝ ι} {c : ℝ} (hc : 0 ≤ c)
    (hzc : ∀ j ∈ T, |z j| ≤ c) :
    |∑ j ∈ T, z j * ⟪A.designCol i, A.designCol j⟫| ≤ A.coherenceFunction s * c := by
  calc |∑ j ∈ T, z j * ⟪A.designCol i, A.designCol j⟫|
      ≤ ∑ j ∈ T, |z j| * |⟪A.designCol i, A.designCol j⟫| := by
        simpa only [abs_mul] using
          abs_sum_le_sum_abs (fun j ↦ z j * ⟪A.designCol i, A.designCol j⟫) T
    _ ≤ ∑ j ∈ T, c * |⟪A.designCol i, A.designCol j⟫| :=
        sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hzc j hj) (abs_nonneg _)
    _ ≤ c * A.coherenceFunction s := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hc
        simpa only [Real.norm_eq_abs] using A.sum_norm_inner_designCol_le_coherenceFunction hi hT
    _ = A.coherenceFunction s * c := mul_comm _ _

/-- For a unit column `a_i`, `⟪a_i, A v⟫ = v_i + ∑_{j ≠ i} v_j ⟪a_i, a_j⟫`. -/
private theorem inner_designCol_toEuclideanLin_eq_add {A : Matrix m ι ℝ} {i : ι}
    (hi : ‖A.designCol i‖ = 1) (v : EuclideanSpace ℝ ι) :
    ⟪A.designCol i, toEuclideanLin A v⟫ =
      v i + ∑ j ∈ univ.erase i, v j * ⟪A.designCol i, A.designCol j⟫ := by
  rw [inner_designCol_toEuclideanLin, ← add_sum_erase _ _ (mem_univ i),
    real_inner_self_eq_norm_sq, hi, one_pow, mul_one]

/-! ### Orthogonal matching pursuit -/

/-- Let `z ≠ 0` be supported on a set `S` of at most `s` unit columns, with
`μ₁(s) + μ₁(s - 1) < 1`. Then some `i ∈ S` has `|⟪a_l, A z⟫| ≤ μ₁(s) |z_i| < |⟪a_i, A z⟫|` for
every `l ∉ S`. -/
private theorem exists_abs_inner_designCol_toEuclideanLin_gt {A : Matrix m ι ℝ} {s : ℕ}
    {S : Finset ι} (hcol : ∀ j ∈ S, ‖A.designCol j‖ = 1)
    (hμ : A.coherenceFunction s + A.coherenceFunction (s - 1) < 1) (hS : #S ≤ s)
    {z : EuclideanSpace ℝ ι} (hz : ∀ j ∉ S, z j = 0) (hz0 : z ≠ 0) :
    ∃ i ∈ S, (∀ l ∉ S, |⟪A.designCol l, toEuclideanLin A z⟫| ≤ A.coherenceFunction s * |z i|) ∧
      A.coherenceFunction s * |z i| < |⟪A.designCol i, toEuclideanLin A z⟫| := by
  have hSne : S.Nonempty := by
    by_contra hS0
    refine hz0 (PiLp.ext fun j ↦ ?_)
    simpa using hz j (by simp [not_nonempty_iff_eq_empty.1 hS0])
  -- `i` is an index of a largest entry of `z`.
  obtain ⟨i, hi, himax⟩ := exists_max_image S (fun j ↦ |z j|) hSne
  have hmax (j : ι) : |z j| ≤ |z i| := by
    by_cases hj : j ∈ S
    · exact himax j hj
    · rw [hz j hj, abs_zero]
      exact abs_nonneg _
  have hzi : 0 < |z i| := by
    refine lt_of_le_of_ne (abs_nonneg _) fun h ↦ hz0 (PiLp.ext fun j ↦ ?_)
    simpa using abs_nonpos_iff.1 ((hmax j).trans h.ge)
  refine ⟨i, hi, fun l hl ↦ ?_, ?_⟩
  · -- the entries off `S` vanish, so only the columns of `S` contribute
    rw [inner_designCol_toEuclideanLin,
      ← sum_subset (subset_univ S) fun j _ hj ↦ by rw [hz j hj, zero_mul]]
    exact A.abs_sum_mul_inner_designCol_le hl hS (abs_nonneg _) fun j _ ↦ hmax j
  · -- the diagonal term `z_i` dominates the off-diagonal sum over `S.erase i`
    set R := ∑ j ∈ S.erase i, z j * ⟪A.designCol i, A.designCol j⟫
    have hR : |R| ≤ A.coherenceFunction (s - 1) * |z i| :=
      A.abs_sum_mul_inner_designCol_le (notMem_erase i S)
        (by rw [card_erase_of_mem hi]; omega) (abs_nonneg _) fun j _ ↦ hmax j
    have hAz : ⟪A.designCol i, toEuclideanLin A z⟫ = z i + R := by
      rw [inner_designCol_toEuclideanLin_eq_add (hcol i hi), ← sum_subset
        (erase_subset_erase i (subset_univ S)) fun j hj hjS ↦ ?_]
      rw [hz j fun hjS' ↦ hjS (mem_erase.2 ⟨(mem_erase.1 hj).1, hjS'⟩), zero_mul]
    have htri : |z i| ≤ |z i + R| + |R| := by
      simpa using abs_sub (z i + R) R
    rw [hAz]
    nlinarith [A.coherenceFunction_nonneg (s - 1)]

/-- **Recovery by orthogonal matching pursuit under the coherence condition**
(Foucart–Rauhut, Theorem 5.14): if `A` has unit columns and `μ₁(s) + μ₁(s - 1) < 1`, then every
run of `s` steps of orthogonal matching pursuit from `y = A x`, with `x` `s`-sparse, passes
through `x`. -/
theorem exists_le_eq_of_isOMPRun_of_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1)
    (hμ : A.coherenceFunction s + A.coherenceFunction (s - 1) < 1)
    (x : EuclideanSpace ℝ ι) (hx : hammingNorm (WithLp.ofLp x) ≤ s)
    {T : ℕ → Finset ι} {xs : ℕ → EuclideanSpace ℝ ι}
    (hrun : IsOMPRun A (toEuclideanLin A x) s T xs) :
    ∃ k ≤ s, xs k = x := by
  set S : Finset ι := {j | x j ≠ 0}
  have hS : #S ≤ s := hx
  have hxS : ∀ j ∉ S, x j = 0 := fun j hj ↦ by simpa [S] using hj
  have hinj (z : EuclideanSpace ℝ ι) (hz : ∀ l ∉ S, z l = 0) (hAz : toEuclideanLin A z = 0) :
      z = 0 := by
    by_contra hz0
    obtain ⟨i, -, -, hlt⟩ :=
      exists_abs_inner_designCol_toEuclideanLin_gt (fun j _ ↦ hcol j) hμ hS hz hz0
    rw [hAz, inner_zero_right, abs_zero] at hlt
    exact hlt.not_ge (mul_nonneg (A.coherenceFunction_nonneg s) (abs_nonneg _))
  have hsep (z : EuclideanSpace ℝ ι) (hz : ∀ l ∉ S, z l = 0) (hAz : toEuclideanLin A z ≠ 0)
      (l : ι) (hl : l ∉ S) : ∃ j ∈ S,
        |⟪A.designCol l, toEuclideanLin A z⟫| < |⟪A.designCol j, toEuclideanLin A z⟫| := by
    obtain ⟨i, hi, hle, hlt⟩ := exists_abs_inner_designCol_toEuclideanLin_gt
      (fun j _ ↦ hcol j) hμ hS hz fun h ↦ hAz (by rw [h, map_zero])
    exact ⟨i, hi, (hle l hl).trans_lt hlt⟩
  obtain ⟨k, hk, hxk⟩ := S.exists_le_eq_of_isOMPRun hinj hsep x hxS (hrun.mono hS)
  exact ⟨k, hk.trans hS, hxk⟩

/-! ### Basis pursuit -/

/-- For a kernel vector `v` of `A` and a set `S` of at most `s` unit columns,
`(1 - μ₁(s - 1)) ‖v_S‖₁ ≤ μ₁(s) ‖v_{Sᶜ}‖₁`. -/
theorem one_sub_coherenceFunction_mul_restrictedL1Norm_le {A : Matrix m ι ℝ} {s : ℕ}
    {S : Finset ι} (hcol : ∀ j ∈ S, ‖A.designCol j‖ = 1) (hS : #S ≤ s)
    {v : EuclideanSpace ℝ ι} (hv : toEuclideanLin A v = 0) :
    (1 - A.coherenceFunction (s - 1)) * v.restrictedL1Norm S ≤
      A.coherenceFunction s * v.restrictedL1Norm Sᶜ := by
  set g : ι → ι → ℝ := fun i j ↦ |⟪A.designCol i, A.designCol j⟫| with hg
  -- each entry `|v_i|`, `i ∈ S`, is bounded by the off-diagonal terms of row `i`
  have hrow (i : ι) (hi : i ∈ S) :
      |v i| ≤ ∑ j ∈ S.erase i, |v j| * g i j + ∑ j ∈ Sᶜ, |v j| * g i j := by
    have h0 := inner_designCol_toEuclideanLin_eq_add (hcol i hi) v
    rw [hv, inner_zero_right] at h0
    have hsplit : univ.erase i = S.erase i ∪ Sᶜ := by
      ext j
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
      grind
    rw [eq_neg_of_add_eq_zero_left h0.symm, abs_neg, ← sum_union
      (disjoint_compl_right.mono_left (erase_subset i S)), ← hsplit]
    simpa only [hg, abs_mul] using
      abs_sum_le_sum_abs (fun j ↦ v j * ⟪A.designCol i, A.designCol j⟫) (univ.erase i)
  -- the column sums of `g` over `S.erase j` and over `S` are bounded by the coherence function
  have hin (j : ι) (hj : j ∈ S) : ∑ i ∈ S.erase j, g i j ≤ A.coherenceFunction (s - 1) := by
    simpa only [hg, real_inner_comm (A.designCol j), Real.norm_eq_abs] using
      A.sum_norm_inner_designCol_le_coherenceFunction (s := s - 1) (notMem_erase j S)
        (by rw [card_erase_of_mem hj]; omega)
  have hout (j : ι) (hj : j ∈ Sᶜ) : ∑ i ∈ S, g i j ≤ A.coherenceFunction s := by
    simpa only [hg, real_inner_comm (A.designCol j), Real.norm_eq_abs] using
      A.sum_norm_inner_designCol_le_coherenceFunction (mem_compl.1 hj) hS
  have hswap : ∑ i ∈ S, ∑ j ∈ S.erase i, |v j| * g i j =
      ∑ j ∈ S, |v j| * ∑ i ∈ S.erase j, g i j := by
    simp_rw [mul_sum]
    refine sum_comm' (f := fun i j ↦ |v j| * g i j) fun i j ↦ ?_
    simp only [mem_erase]
    exact ⟨fun ⟨hi, hji, hj⟩ ↦ ⟨⟨hji.symm, hi⟩, hj⟩, fun ⟨⟨hij, hi⟩, hj⟩ ↦ ⟨hi, hij.symm, hj⟩⟩
  have h1 : ∑ i ∈ S, ∑ j ∈ S.erase i, |v j| * g i j ≤
      A.coherenceFunction (s - 1) * v.restrictedL1Norm S := by
    rw [hswap, restrictedL1Norm_def, mul_sum]
    exact sum_le_sum fun j hj ↦ by
      rw [mul_comm (A.coherenceFunction _)]
      exact mul_le_mul_of_nonneg_left (hin j hj) (abs_nonneg _)
  have h2 : ∑ i ∈ S, ∑ j ∈ Sᶜ, |v j| * g i j ≤ A.coherenceFunction s * v.restrictedL1Norm Sᶜ := by
    rw [sum_comm, restrictedL1Norm_def, mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [← mul_sum, mul_comm (A.coherenceFunction _)]
    exact mul_le_mul_of_nonneg_left (hout j hj) (abs_nonneg _)
  have hsum : v.restrictedL1Norm S ≤
      ∑ i ∈ S, ∑ j ∈ S.erase i, |v j| * g i j + ∑ i ∈ S, ∑ j ∈ Sᶜ, |v j| * g i j := by
    rw [restrictedL1Norm_def, ← sum_add_distrib]
    exact sum_le_sum hrow
  linarith

/-- For a set `S` of at most `s` unit columns with `μ₁(s - 1) < 1`, `A` has the stable null
space property for `S` with constant `μ₁(s) / (1 - μ₁(s - 1))`. -/
theorem hasStableNullspace_of_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ} {S : Finset ι}
    (hcol : ∀ j ∈ S, ‖A.designCol j‖ = 1) (hS : #S ≤ s) (hμ : A.coherenceFunction (s - 1) < 1) :
    A.HasStableNullspace S (A.coherenceFunction s / (1 - A.coherenceFunction (s - 1))) :=
  (hasStableNullspace_def _ _ _).2 fun v hv ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hμ), mul_comm]
    exact one_sub_coherenceFunction_mul_restrictedL1Norm_le hcol hS hv

/-- Under the coherence condition `μ₁(s) + μ₁(s - 1) < 1`, `A` has the null space property for
every set `S` of at most `s` unit columns. -/
theorem hasRestrictedNullspace_of_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ} {S : Finset ι}
    (hcol : ∀ j ∈ S, ‖A.designCol j‖ = 1) (hS : #S ≤ s)
    (hμ : A.coherenceFunction s + A.coherenceFunction (s - 1) < 1) :
    A.HasRestrictedNullspace S := by
  have hμ' : A.coherenceFunction (s - 1) < 1 := by linarith [A.coherenceFunction_nonneg s]
  refine (hasStableNullspace_of_coherenceFunction hcol hS hμ').hasRestrictedNullspace ?_
  rw [div_lt_one (sub_pos.2 hμ')]
  linarith

/-- **Recovery by basis pursuit under the coherence condition** (Foucart–Rauhut,
Theorem 5.15): if `A` has unit columns and `μ₁(s) + μ₁(s - 1) < 1`, then every `s`-sparse `x` is
the unique basis pursuit solution for `y = A x`. -/
theorem isBasisPursuitSolution_iff_of_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1)
    (hμ : A.coherenceFunction s + A.coherenceFunction (s - 1) < 1)
    (x : EuclideanSpace ℝ ι) (hx : hammingNorm (WithLp.ofLp x) ≤ s)
    (b : EuclideanSpace ℝ ι) :
    A.IsBasisPursuitSolution (toEuclideanLin A x) b ↔ b = x := by
  set S : Finset ι := {j | x j ≠ 0}
  have hxS : ∀ j ∉ S, x j = 0 := fun j hj ↦ by simpa [S] using hj
  exact (A.hasRestrictedNullspace_iff_basisPursuit S).1
    (hasRestrictedNullspace_of_coherenceFunction (fun j _ ↦ hcol j) hx hμ) x hxS b

end Matrix
