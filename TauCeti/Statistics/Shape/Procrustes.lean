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
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Trace.SpecialOrthogonal
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Ordinary Procrustes analysis

A configuration of points in `ℝᵐ` is given by the rows of a matrix `Z`. It is a pre-shape if its
centroid is `0` and its size `(∑ᵢⱼ Zᵢⱼ²)^(1/2)` is `1`. Two configurations `Z₁`, `Z₂` are compared
by rotating `Z₁` onto `Z₂` as well as possible. Since

  `∑ᵢⱼ (Z₂ - Z₁ R)ᵢⱼ² = ∑ᵢⱼ (Z₂)ᵢⱼ² + ∑ᵢⱼ (Z₁)ᵢⱼ² - 2 tr (Z₂ᵀ Z₁ R)`,

the best rotation `R ∈ SO(m)` maximizes `tr (Z₂ᵀ Z₁ R)`, and the maximum is the Procrustes cosine of
`Z₁` and `Z₂`. It is the sum of the singular values of `A = Z₂ᵀ Z₁` if `det A ≥ 0`. If `det A < 0`,
the best orthogonal matrix is a reflection, and for the best rotation the smallest singular value
changes its sign. In structural biology this is the superposition of two structures by the algorithm
of Kabsch.

## Main definitions

* `TauCeti.IsPreshape`: centred configurations of unit size.
* `TauCeti.procrustesCos`: the supremum of `tr (Z₂ᵀ Z₁ R)` over the rotations `R`.

## Main results

* `TauCeti.isGreatest_procrustesCos`: the supremum is attained.
* `TauCeti.procrustesCos_eq`: its value through the eigenvalues of `Aᵀ A`, for `A = Z₂ᵀ Z₁`;
  `TauCeti.procrustesCos_eq_kyFanSum_sub` is the form with singular values.
* `TauCeti.procrustesCos_nonneg`: it is nonnegative in every dimension except one.
* `TauCeti.procrustesCos_comm`, `TauCeti.procrustesCos_mul_left`, `TauCeti.procrustesCos_mul_right`:
  it is symmetric and depends only on the configurations up to rotation.
* `TauCeti.sum_sum_sq_sub_mul`: the identity above.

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

open Matrix

namespace TauCeti

variable {k m : Type*} [Fintype k] [Fintype m]

/-- A configuration of points in `ℝᵐ`, given by the rows of a matrix `Z`, is a **pre-shape** if its
centroid is `0` and its size `(∑ᵢⱼ Zᵢⱼ²)^(1/2)` is `1`. -/
structure IsPreshape (Z : Matrix k m ℝ) : Prop where
  /-- The points have centroid `0`. -/
  sum_apply_eq_zero : ∀ j, ∑ i, Z i j = 0
  /-- The squares of the coordinates have sum `1`. -/
  sum_sum_sq_eq_one : ∑ i, ∑ j, Z i j ^ 2 = 1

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
    simp_rw [← hZ.sum_sum_sq_eq_one, sq, ← trace_transpose_mul_eq_sum]
    rw [transpose_mul, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc _ R,
      (mem_orthogonalGroup_iff m ℝ).1 hR, Matrix.mul_one]

end IsPreshape

variable [DecidableEq m]

/-- The **Procrustes cosine** `sup_{R ∈ SO(m)} tr (Z₂ᵀ Z₁ R)` of two configurations of points in
`ℝᵐ`, given by the rows of `Z₁` and `Z₂`. For pre-shapes it is the largest inner product of `Z₂`
with a rotation of `Z₁`. The supremum is attained, see `TauCeti.isGreatest_procrustesCos`. -/
def procrustesCos (Z₁ Z₂ : Matrix k m ℝ) : ℝ :=
  ⨆ R : specialOrthogonalGroup m ℝ, (Z₂ᵀ * Z₁ * (R : Matrix m m ℝ)).trace

/-- The Procrustes cosine as a supremum over the rotations. -/
theorem procrustesCos_def (Z₁ Z₂ : Matrix k m ℝ) :
    procrustesCos Z₁ Z₂ =
      ⨆ R : specialOrthogonalGroup m ℝ, (Z₂ᵀ * Z₁ * (R : Matrix m m ℝ)).trace :=
  (rfl)

/-- The Procrustes cosine through the singular values of `Z₂ᵀ Z₁`; `TauCeti.procrustesCos_eq` is the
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
      eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues (Z₂ᵀ * Z₁) (e i)
    rw [← Real.sqrt_sq (LinearMap.singularValues_nonneg _ _), ← h,
      ← hA.eigenvalues_apply_equivOfCardEq]
    exact congrArg (fun j ↦ √(hA.eigenvalues j)) (e.symm_apply_apply i).symm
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
  have hR : ((R⁻¹ : specialOrthogonalGroup m ℝ) : Matrix m m ℝ) = (R : Matrix m m ℝ)ᵀ := by
    rw [← star_eq_inv, specialUnitaryGroup.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  rw [Equiv.inv_apply, hR, ← trace_transpose, trace_mul_comm]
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

/-- The sum of the squared distances between the points of `Z₂` and those of the rotated `Z₁`, in
terms of the trace that the Procrustes cosine maximizes. -/
theorem sum_sum_sq_sub_mul (Z₁ Z₂ : Matrix k m ℝ) {R : Matrix m m ℝ}
    (hR : R ∈ orthogonalGroup m ℝ) :
    ∑ i, ∑ j, (Z₂ - Z₁ * R) i j ^ 2 =
      ∑ i, ∑ j, Z₂ i j ^ 2 + ∑ i, ∑ j, Z₁ i j ^ 2 - 2 * (Z₂ᵀ * Z₁ * R).trace := by
  have h₁ : ((Z₁ * R)ᵀ * (Z₁ * R)).trace = (Z₁ᵀ * Z₁).trace := by
    rw [transpose_mul, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc _ R,
      (mem_orthogonalGroup_iff m ℝ).1 hR, Matrix.mul_one]
  have h₂ : ((Z₁ * R)ᵀ * Z₂).trace = (Z₂ᵀ * Z₁ * R).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simp_rw [sq, ← trace_transpose_mul_eq_sum]
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, h₁, h₂, Matrix.mul_assoc]
  ring

/-- The Procrustes cosine of a configuration with itself is its squared size. -/
theorem procrustesCos_self (Z : Matrix k m ℝ) : procrustesCos Z Z = ∑ i, ∑ j, Z i j ^ 2 := by
  refine IsGreatest.csSup_eq ⟨⟨1, by simp [trace_transpose_mul_eq_sum, sq]⟩, ?_⟩
  rintro _ ⟨R, rfl⟩
  have h := sum_sum_sq_sub_mul Z Z R.property.1
  have h₀ : 0 ≤ ∑ i, ∑ j, (Z - Z * (R : Matrix m m ℝ)) i j ^ 2 := by positivity
  simp only
  linarith

/-- The Procrustes cosine of a pre-shape with itself is `1`. -/
theorem IsPreshape.procrustesCos_self {Z : Matrix k m ℝ} (hZ : IsPreshape Z) :
    procrustesCos Z Z = 1 := by
  rw [TauCeti.procrustesCos_self, hZ.sum_sum_sq_eq_one]

end TauCeti
