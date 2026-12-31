/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Trace.SpecialOrthogonal
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Ordinary Procrustes analysis

A configuration of points in `ℝᵐ` is given by the rows of a matrix `Z`. It is a pre-shape if its
centroid is `0` and its size `(∑ᵢⱼ Zᵢⱼ²)^(1/2)` is `1`. Two configurations `Z₁`, `Z₂` are compared
by rotating `Z₁` onto `Z₂` as well as possible. Since

  `∑ᵢⱼ (Z₂ - Z₁ R)ᵢⱼ² = ∑ᵢⱼ (Z₂)ᵢⱼ² + ∑ᵢⱼ (Z₁)ᵢⱼ² - 2 tr (Z₂ᵀ Z₁ R)`,

the best rotation `R ∈ SO(m)` maximizes `tr (Z₂ᵀ Z₁ R)`, and the maximum is the Procrustes cosine of
`Z₁` and `Z₂`. It is the sum of the singular values of `A = Z₂ᵀ Z₁` if `det A ≥ 0`. If `det A < 0`,
the best orthogonal matrix reverses the orientation, and for the best rotation the smallest singular
value changes its sign. In structural biology this is the superposition of two structures by the
algorithm of Kabsch.

## Main definitions

* `Matrix.IsPreshape`: centred configurations of unit size.
* `Matrix.procrustesCos`: the supremum of `tr (Z₂ᵀ Z₁ R)` over the rotations `R`.

## Main results

* `Matrix.isGreatest_procrustesCos`: the supremum is attained.
* `Matrix.procrustesCos_eq`: its value through the eigenvalues of `Aᵀ A`, for `A = Z₂ᵀ Z₁`;
  `Matrix.procrustesCos_eq_kyFanSum_sub` is the form with singular values.
* `Matrix.procrustesCos_nonneg`: it is nonnegative in every dimension except one.
* `Matrix.procrustesCos_comm`, `Matrix.procrustesCos_mul_left`, `Matrix.procrustesCos_mul_right`:
  it is symmetric and depends only on the configurations up to rotation.

The identity above is `Matrix.sum_sum_sq_sub_mul`.

## References

* I. L. Dryden and K. V. Mardia, *Statistical Shape Analysis*, Wiley, 1998, Definition 4.12 and
  Result 4.1, p. 61, and Result 5.1, pp. 84–85.
* K. V. Mardia, J. T. Kent and J. M. Bibby, *Multivariate Analysis*, Academic Press, 1979,
  Theorem 14.7.1, p. 416, for orthogonal matrices.
* W. Kabsch, *A discussion of the solution for the best rotation to relate two sets of vectors*,
  Acta Cryst. A34 (1978), 827–828.
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

variable {k m : Type*} [Fintype k] [Fintype m]

/-- A configuration of points in `ℝᵐ`, given by the rows of a matrix `Z`, is a **pre-shape** if its
centroid is `0` and its size `(∑ᵢⱼ Zᵢⱼ²)^(1/2)` is `1`. -/
structure IsPreshape (Z : Matrix k m ℝ) : Prop where
  /-- The points have centroid `0`. -/
  sum_apply_eq_zero : ∀ j, ∑ i, Z i j = 0
  /-- The squares of the coordinates have sum `1`. -/
  sum_sum_sq_eq_one : ∑ i, ∑ j, Z i j ^ 2 = 1

/-- Points that all lie at the origin do not form a pre-shape: their size is `0`. -/
@[simp]
theorem not_isPreshape_zero : ¬ IsPreshape (0 : Matrix k m ℝ) := fun h ↦ by
  simpa using h.sum_sum_sq_eq_one

/-- Dividing a nonzero centred configuration by its size gives a pre-shape. -/
theorem isPreshape_inv_smul (Z : Matrix k m ℝ) (hc : ∀ j, ∑ i, Z i j = 0) (hZ : Z ≠ 0) :
    IsPreshape ((Real.sqrt (∑ i, ∑ j, Z i j ^ 2))⁻¹ • Z) where
  sum_apply_eq_zero j := by simp [← Finset.mul_sum, hc]
  sum_sum_sq_eq_one := by
    rw [sum_sum_smul_sq, inv_pow, Real.sq_sqrt (by positivity),
      inv_mul_cancel₀ (Z.sum_sum_sq_pos hZ).ne']

namespace IsPreshape

variable {Z : Matrix k m ℝ}

/-- The reflection of a pre-shape in the origin is a pre-shape. -/
protected theorem neg (hZ : IsPreshape Z) : IsPreshape (-Z) where
  sum_apply_eq_zero j := by simp [hZ.sum_apply_eq_zero j]
  sum_sum_sq_eq_one := by simpa using hZ.sum_sum_sq_eq_one

/-- A rotated or reflected pre-shape is a pre-shape. -/
theorem mul_of_mem_orthogonalGroup [DecidableEq m] (hZ : IsPreshape Z) {R : Matrix m m ℝ}
    (hR : R ∈ orthogonalGroup m ℝ) : IsPreshape (Z * R) where
  sum_apply_eq_zero j := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hZ.sum_apply_eq_zero, zero_mul, Finset.sum_const_zero]
  sum_sum_sq_eq_one := by
    rw [Z.sum_sum_sq_mul_of_mul_transpose_eq_one ((mem_orthogonalGroup_iff m ℝ).1 hR),
      hZ.sum_sum_sq_eq_one]

end IsPreshape

variable [DecidableEq m]

/-- The **Procrustes cosine** `sup_{R ∈ SO(m)} tr (Z₂ᵀ Z₁ R)` of two configurations of points in
`ℝᵐ`, given by the rows of `Z₁` and `Z₂`. For pre-shapes it is the largest inner product of `Z₂`
with a rotation of `Z₁`. The supremum is attained, see `Matrix.isGreatest_procrustesCos`. -/
def procrustesCos (Z₁ Z₂ : Matrix k m ℝ) : ℝ :=
  ⨆ R : specialOrthogonalGroup m ℝ, (Z₂ᵀ * Z₁ * (R : Matrix m m ℝ)).trace

/-- The Procrustes cosine as a supremum over the rotations. -/
theorem procrustesCos_def (Z₁ Z₂ : Matrix k m ℝ) :
    procrustesCos Z₁ Z₂ =
      ⨆ R : specialOrthogonalGroup m ℝ, (Z₂ᵀ * Z₁ * (R : Matrix m m ℝ)).trace :=
  (rfl)

/-- The Procrustes cosine through the singular values of `Z₂ᵀ Z₁`; `Matrix.procrustesCos_eq` is the
same formula in terms of eigenvalues. -/
theorem procrustesCos_eq_kyFanSum_sub (Z₁ Z₂ : Matrix k m ℝ) :
    procrustesCos Z₁ Z₂ = (Z₂ᵀ * Z₁).toEuclideanLin.kyFanSum (Fintype.card m) -
      if (Z₂ᵀ * Z₁).det < 0 then
        2 * (Z₂ᵀ * Z₁).toEuclideanLin.minimalStretch else 0 := by
  exact (isGreatest_trace_mul_specialOrthogonalGroup _).csSup_eq

/-- The supremum in the definition of the Procrustes cosine is attained: some rotation of `Z₁` is
optimally superimposed on `Z₂`. -/
theorem isGreatest_procrustesCos (Z₁ Z₂ : Matrix k m ℝ) :
    IsGreatest
      (Set.range fun R : specialOrthogonalGroup m ℝ ↦ (Z₂ᵀ * Z₁ * (R : Matrix m m ℝ)).trace)
      (procrustesCos Z₁ Z₂) := by
  rw [procrustesCos_eq_kyFanSum_sub]
  exact isGreatest_trace_mul_specialOrthogonalGroup _

/-- **Ordinary Procrustes analysis.** For `A = Z₂ᵀ Z₁` with singular values `σᵢ`, the square roots
of the eigenvalues of `Aᵀ A`, the Procrustes cosine is `∑ᵢ σᵢ` if `det A ≥ 0` and
`∑ᵢ σᵢ - 2 minᵢ σᵢ` if `det A < 0`. -/
theorem procrustesCos_eq (Z₁ Z₂ : Matrix k m ℝ)
    (hA : ((Z₂ᵀ * Z₁)ᵀ * (Z₂ᵀ * Z₁)).IsHermitian) :
    procrustesCos Z₁ Z₂ = ∑ i, √(hA.eigenvalues i) -
      if (Z₂ᵀ * Z₁).det < 0 then 2 * ⨅ i, √(hA.eigenvalues i) else 0 := by
  let e : m ≃ Fin (Fintype.card m) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have hσ (i : m) : √(hA.eigenvalues i) = (Z₂ᵀ * Z₁).toEuclideanLin.singularValues (e i) := by
    have h : hA.eigenvalues₀ (e i) = (Z₂ᵀ * Z₁).toEuclideanLin.singularValues (e i) ^ 2 :=
      (congrFun (hA.eigenvalues₀_congr (by rw [conjTranspose_eq_transpose_of_trivial])
        (isHermitian_conjTranspose_mul_self _)) (e i)).trans
        (eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues (Z₂ᵀ * Z₁) (e i))
    rw [← hA.eigenvalues₀_equivOfCardEq_symm i, h,
      Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]
  have hsum : ∑ i, √(hA.eigenvalues i) =
      (Z₂ᵀ * Z₁).toEuclideanLin.kyFanSum (Fintype.card m) := by
    simp_rw [hσ]
    rw [LinearMap.kyFanSum_def, e.sum_comp fun i : Fin _ ↦
      (Z₂ᵀ * Z₁).toEuclideanLin.singularValues i, Fin.sum_univ_eq_sum_range]
  rw [procrustesCos_eq_kyFanSum_sub, hsum]
  split_ifs with hdet
  · have hm : Nonempty m := by
      by_contra h
      rw [not_nonempty_iff] at h
      norm_num [det_isEmpty] at hdet
    have hpos := Fintype.card_pos (α := m)
    rw [LinearMap.minimalStretch_def, finrank_euclideanSpace]
    congr 2
    refine (IsLeast.csInf_eq (s := Set.range fun i ↦ √(hA.eigenvalues i))
      ⟨⟨e.symm ⟨Fintype.card m - 1, by lia⟩, (hσ _).trans (by simp)⟩, ?_⟩).symm
    rintro _ ⟨i, rfl⟩
    simp only [hσ]
    exact LinearMap.singularValues_antitone _ (by lia)
  · rfl

/-- In every dimension except one the Procrustes cosine is nonnegative. -/
theorem procrustesCos_nonneg (Z₁ Z₂ : Matrix k m ℝ) (hm : Fintype.card m ≠ 1) :
    0 ≤ procrustesCos Z₁ Z₂ := by
  rw [procrustesCos_eq_kyFanSum_sub]
  set T := (Z₂ᵀ * Z₁).toEuclideanLin
  split_ifs with hdet
  · obtain hm | hm := Nat.lt_or_gt_of_ne hm
    · have := Fintype.card_eq_zero_iff.1 (Nat.lt_one_iff.1 hm)
      norm_num [det_isEmpty] at hdet
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hm)
    have h₁ : T.minimalStretch ≤ T.singularValues n :=
      T.minimalStretch_le_singularValues (by simp [hn])
    have h₂ : T.minimalStretch ≤ T.singularValues (n + 1) :=
      T.minimalStretch_le_singularValues (by simp [hn])
    have h₃ := T.kyFanSum_nonneg n
    rw [hn, T.kyFanSum_succ, T.kyFanSum_succ]
    linarith
  · simpa using T.kyFanSum_nonneg _

/-- The Procrustes cosine is symmetric. -/
theorem procrustesCos_comm (Z₁ Z₂ : Matrix k m ℝ) :
    procrustesCos Z₁ Z₂ = procrustesCos Z₂ Z₁ := by
  refine (Equiv.inv (specialOrthogonalGroup m ℝ)).iSup_congr fun R ↦ ?_
  rw [Equiv.inv_apply, coe_specialOrthogonalGroup_inv, ← trace_transpose, trace_mul_comm]
  simp [Matrix.mul_assoc]

/-- The Procrustes cosine does not change if the first configuration is rotated. -/
@[simp]
theorem procrustesCos_mul_left (Z₁ Z₂ : Matrix k m ℝ) (R : specialOrthogonalGroup m ℝ) :
    procrustesCos (Z₁ * (R : Matrix m m ℝ)) Z₂ = procrustesCos Z₁ Z₂ :=
  (Equiv.mulLeft R).iSup_congr fun Q ↦ by simp [Matrix.mul_assoc]

/-- The Procrustes cosine does not change if the second configuration is rotated. -/
@[simp]
theorem procrustesCos_mul_right (Z₁ Z₂ : Matrix k m ℝ) (R : specialOrthogonalGroup m ℝ) :
    procrustesCos Z₁ (Z₂ * (R : Matrix m m ℝ)) = procrustesCos Z₁ Z₂ := by
  rw [procrustesCos_comm, procrustesCos_mul_left, procrustesCos_comm]

/-- The Procrustes cosine of a configuration with all points at the origin is `0`. -/
@[simp]
theorem procrustesCos_zero_left (Z : Matrix k m ℝ) : procrustesCos 0 Z = 0 := by
  simp [procrustesCos_def]

/-- The Procrustes cosine with a configuration with all points at the origin is `0`. -/
@[simp]
theorem procrustesCos_zero_right (Z : Matrix k m ℝ) : procrustesCos Z 0 = 0 := by
  simp [procrustesCos_def]

/-- The Procrustes cosine of a configuration with itself is its squared size. -/
@[simp]
theorem procrustesCos_self (Z : Matrix k m ℝ) : procrustesCos Z Z = ∑ i, ∑ j, Z i j ^ 2 := by
  refine IsGreatest.csSup_eq ⟨⟨1, by simp [trace_transpose_mul_eq_sum, sq]⟩, ?_⟩
  rintro _ ⟨R, rfl⟩
  have h := sum_sum_sq_sub_mul Z Z ((mem_orthogonalGroup_iff m ℝ).1 R.property.1)
  have h₀ : 0 ≤ ∑ i, ∑ j, (Z - Z * (R : Matrix m m ℝ)) i j ^ 2 := by positivity
  simp only
  linarith

/-- The Procrustes cosine of a pre-shape with itself is `1`. -/
@[simp high]
theorem IsPreshape.procrustesCos_self {Z : Matrix k m ℝ} (hZ : IsPreshape Z) :
    procrustesCos Z Z = 1 := by
  rw [Matrix.procrustesCos_self, hZ.sum_sum_sq_eq_one]

/-- The Procrustes cosine is homogeneous for nonnegative factors. -/
theorem procrustesCos_smul_left {β : ℝ} (hβ : 0 ≤ β) (Z₁ Z₂ : Matrix k m ℝ) :
    procrustesCos (β • Z₁) Z₂ = β * procrustesCos Z₁ Z₂ := by
  simp only [procrustesCos_def, Real.mul_iSup_of_nonneg hβ, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul]

/-- Scaling the second configuration by a nonnegative factor scales the Procrustes cosine. -/
theorem procrustesCos_smul_right {β : ℝ} (hβ : 0 ≤ β) (Z₁ Z₂ : Matrix k m ℝ) :
    procrustesCos Z₁ (β • Z₂) = β * procrustesCos Z₁ Z₂ := by
  rw [procrustesCos_comm, procrustesCos_smul_left hβ, procrustesCos_comm]

/-- Twice the Procrustes cosine is at most the sum of the squared sizes. -/
theorem two_mul_procrustesCos_le (Z₁ Z₂ : Matrix k m ℝ) :
    2 * procrustesCos Z₁ Z₂ ≤ ∑ i, ∑ j, Z₁ i j ^ 2 + ∑ i, ∑ j, Z₂ i j ^ 2 := by
  obtain ⟨R, hR⟩ := (isGreatest_procrustesCos Z₁ Z₂).1
  have h := sum_sum_sq_sub_mul Z₁ Z₂ ((mem_orthogonalGroup_iff m ℝ).1 R.property.1)
  have h₀ : 0 ≤ ∑ i, ∑ j, (Z₂ - Z₁ * (R : Matrix m m ℝ)) i j ^ 2 := by positivity
  simp only at hR
  linarith

variable {Z₁ Z₂ : Matrix k m ℝ}

/-- The Procrustes cosine of two pre-shapes is at most `1`. -/
theorem IsPreshape.procrustesCos_le_one (h₁ : IsPreshape Z₁) (h₂ : IsPreshape Z₂) :
    procrustesCos Z₁ Z₂ ≤ 1 := by
  have h := two_mul_procrustesCos_le Z₁ Z₂
  rw [h₁.sum_sum_sq_eq_one, h₂.sum_sum_sq_eq_one] at h
  linarith

/-- The Procrustes cosine of two pre-shapes is at least `-1`. The bound is attained only for
`m = 1`, see `Matrix.procrustesCos_nonneg`. -/
theorem IsPreshape.neg_one_le_procrustesCos (h₁ : IsPreshape Z₁) (h₂ : IsPreshape Z₂) :
    -1 ≤ procrustesCos Z₁ Z₂ := by
  have h := ((isGreatest_procrustesCos (-Z₁) Z₂).2 ⟨1, rfl⟩).trans
    (h₁.neg.procrustesCos_le_one h₂)
  have hle := (isGreatest_procrustesCos Z₁ Z₂).2 ⟨1, rfl⟩
  simp only [OneMemClass.coe_one, Matrix.mul_one, Matrix.mul_neg, trace_neg] at h hle
  linarith

end Matrix
