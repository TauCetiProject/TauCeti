/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.CenteredScatter

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.LogDet.TraceInequality

/-!
# The scatter matrix and the Gaussian likelihood of a finite sample

For a finite sample `x : ι → EuclideanSpace ℝ d` with mean `a` this file studies the *scatter
matrix* `A = ∑ᵢ (xᵢ - a) (xᵢ - a)ᵀ`, the matrix of the centered scatter operator
`TauCeti.centeredScatter` (the uncentered, normalized analogue is `Matrix.sampleSecondMoment`),
and the *Gaussian negative log-likelihood*
`L(m, C) = (n / 2) log det C + (1 / 2) ∑ᵢ (xᵢ - m)ᵀ C⁻¹ (xᵢ - m)`
of a mean `m` and a covariance matrix `C`, where `n` is the sample size and the additive constant
`(n d / 2) log (2 π)` is dropped. Centering at the sample mean gives
`L(m, C) = (n / 2) log det C + (1 / 2) tr (A * C⁻¹) + (n / 2) (a - m)ᵀ C⁻¹ (a - m)`,
and the inequality `log det S + d ≤ log det C + tr (S * C⁻¹)` then shows that, when the scatter
matrix is positive definite, `L` has the unique minimizer `(a, A / n)` over all means and all
positive definite covariance matrices: the maximum likelihood estimator of a Gaussian sample.

## Main definitions

* `TauCeti.matrixQuadraticForm A x`: the quadratic form `xᵀ A x` of a real square matrix.
* `TauCeti.scatterMatrix x`: the scatter matrix of a finite sample.
* `TauCeti.gaussianNegLogLikelihood x m C`: the Gaussian negative log-likelihood, without its
  constant term.

## Main results

* `TauCeti.posSemidef_scatterMatrix`, `TauCeti.scatterMatrix_eq_sum_sub`: the scatter matrix is
  positive semidefinite, and it equals `∑ᵢ xᵢ xᵢᵀ - n a aᵀ`.
* `TauCeti.sum_matrixQuadraticForm_sub`: the centering identity
  `∑ᵢ (xᵢ - m)ᵀ B (xᵢ - m) = tr (A * B) + n (a - m)ᵀ B (a - m)`.
* `TauCeti.gaussianNegLogLikelihood_finiteMean_le`: the Gaussian negative log-likelihood is
  minimal at the sample mean and the scatter matrix divided by the sample size.
* `TauCeti.gaussianNegLogLikelihood_eq_iff`: the minimizer is unique.

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley, 2003,
  Lemma 3.2.1, Lemma 3.2.2 and Theorem 3.2.1, pp. 68-70.

Adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD).
-/

public section

open Matrix InnerProductSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-! ### The quadratic form of a matrix -/

/-- The quadratic form `x ↦ xᵀ A x` of a real square matrix on Euclidean space. -/
noncomputable def matrixQuadraticForm (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫

/-- The quadratic form of a matrix is the inner product of a vector with its image. -/
theorem matrixQuadraticForm_def (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    matrixQuadraticForm A x = ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫ :=
  (rfl)

/-- The quadratic form of a matrix on coordinates. -/
theorem matrixQuadraticForm_eq_dotProduct (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    matrixQuadraticForm A x = x.ofLp ⬝ᵥ A *ᵥ x.ofLp :=
  inner_toEuclideanCLM A x x

/-- The quadratic form of a matrix vanishes at zero. -/
@[simp]
theorem matrixQuadraticForm_zero_right (A : Matrix d d ℝ) : matrixQuadraticForm A 0 = 0 := by
  simp [matrixQuadraticForm_def]

/-- The quadratic form of the identity matrix is the squared norm. -/
@[simp]
theorem matrixQuadraticForm_one (x : EuclideanSpace ℝ d) : matrixQuadraticForm 1 x = ‖x‖ ^ 2 := by
  simp [matrixQuadraticForm_def]

/-- The quadratic form is homogeneous in the matrix. -/
theorem matrixQuadraticForm_smul (c : ℝ) (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    matrixQuadraticForm (c • A) x = c * matrixQuadraticForm A x := by
  simp [matrixQuadraticForm_def, real_inner_smul_right]

/-- The quadratic form of a matrix is continuous. -/
@[fun_prop]
theorem continuous_matrixQuadraticForm (A : Matrix d d ℝ) :
    Continuous (matrixQuadraticForm A) :=
  continuous_id.inner (toEuclideanCLM (𝕜 := ℝ) A).continuous

/-- The quadratic form of a matrix is measurable. -/
@[fun_prop]
theorem measurable_matrixQuadraticForm (A : Matrix d d ℝ) :
    Measurable (matrixQuadraticForm A) :=
  (continuous_matrixQuadraticForm A).measurable

/-- The quadratic form of a positive semidefinite matrix is nonnegative. -/
theorem matrixQuadraticForm_nonneg {A : Matrix d d ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ d) : 0 ≤ matrixQuadraticForm A x := by
  rw [matrixQuadraticForm_eq_dotProduct]
  simpa using hA.dotProduct_mulVec_nonneg x.ofLp

/-- The quadratic form of a positive definite matrix is positive away from zero. -/
theorem matrixQuadraticForm_pos {A : Matrix d d ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ d}
    (hx : x ≠ 0) : 0 < matrixQuadraticForm A x := by
  rw [matrixQuadraticForm_eq_dotProduct]
  simpa using hA.dotProduct_mulVec_pos (x := x.ofLp) fun h ↦ hx (WithLp.ofLp_injective 2 h)

/-- The quadratic form of a positive definite matrix vanishes only at zero. -/
theorem matrixQuadraticForm_eq_zero_iff {A : Matrix d d ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ d} : matrixQuadraticForm A x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (matrixQuadraticForm_pos hA hx).ne' h, by rintro rfl; simp⟩

/-! ### The scatter matrix -/

/-- The scatter matrix `∑ᵢ (xᵢ - a) (xᵢ - a)ᵀ` of a finite sample in Euclidean space, where
`a` is the sample mean: the matrix of the centered scatter operator. Divided by the sample size
it is the sample covariance matrix. -/
noncomputable def scatterMatrix (x : ι → EuclideanSpace ℝ d) : Matrix d d ℝ :=
  (toEuclideanCLM (𝕜 := ℝ)).symm (centeredScatter ℝ x)

/-- The scatter matrix is the matrix of the centered scatter operator. -/
theorem scatterMatrix_def (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x = (toEuclideanCLM (𝕜 := ℝ)).symm (centeredScatter ℝ x) :=
  (rfl)

/-- The operator of the scatter matrix is the centered scatter operator. -/
@[simp]
theorem toEuclideanCLM_scatterMatrix (x : ι → EuclideanSpace ℝ d) :
    toEuclideanCLM (𝕜 := ℝ) (scatterMatrix x) = centeredScatter ℝ x :=
  StarAlgEquiv.apply_symm_apply _ _

/-- The entries of the scatter matrix. -/
theorem scatterMatrix_apply (x : ι → EuclideanSpace ℝ d) (j k : d) :
    scatterMatrix x j k =
      ∑ i, (x i j - finiteMean ℝ x j) * (x i k - finiteMean ℝ x k) := by
  simp [scatterMatrix_def, EuclideanSpace.inner_single_right, mul_comm]

/-- The scatter matrix as a sum of rank-one matrices. -/
theorem scatterMatrix_eq_sum_vecMulVec (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x =
      ∑ i, vecMulVec (x i - finiteMean ℝ x).ofLp (x i - finiteMean ℝ x).ofLp := by
  ext j k
  simp [scatterMatrix_apply, Matrix.sum_apply, vecMulVec_apply]

/-- The scatter matrix is positive semidefinite. -/
theorem posSemidef_scatterMatrix (x : ι → EuclideanSpace ℝ d) : (scatterMatrix x).PosSemidef := by
  rw [scatterMatrix_eq_sum_vecMulVec]
  exact Matrix.posSemidef_sum _ fun i _ ↦ by
    simpa using posSemidef_vecMulVec_self_star (x i - finiteMean ℝ x).ofLp

/-- The scatter matrix is symmetric. -/
theorem isSymm_scatterMatrix (x : ι → EuclideanSpace ℝ d) : (scatterMatrix x).IsSymm :=
  (posSemidef_scatterMatrix x).isHermitian

/-- The scatter matrix of a sample is the sum of the rank-one matrices `xᵢ xᵢᵀ` less the sample
size times the rank-one matrix `a aᵀ` of the sample mean `a`. -/
theorem scatterMatrix_eq_sum_sub (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x = ∑ i, vecMulVec (x i).ofLp (x i).ofLp -
      (Fintype.card ι : ℝ) • vecMulVec (finiteMean ℝ x).ofLp (finiteMean ℝ x).ofLp := by
  have hs (j : d) : ∑ i, x i j = Fintype.card ι * finiteMean ℝ x j := by
    simpa using congrArg (fun v : EuclideanSpace ℝ d ↦ v j)
      (sum_eq_card_smul_finiteMean (R := ℝ) x)
  ext j k
  rw [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, scatterMatrix_apply]
  simp only [vecMulVec_apply, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The scatter matrix of a sample of at most one point is zero. -/
@[simp]
theorem scatterMatrix_of_subsingleton [Subsingleton ι] (x : ι → EuclideanSpace ℝ d) :
    scatterMatrix x = 0 := by
  ext j k
  rw [scatterMatrix_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h : x i - finiteMean ℝ x = 0 := by
    rw [← Fintype.sum_subsingleton (fun i ↦ x i - finiteMean ℝ x) i]
    exact sum_sub_finiteMean x
  have hj : x i j - finiteMean ℝ x j = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ d ↦ v j) h
  rw [hj, zero_mul]

/-- **Centering a sum of quadratic forms.** The sum of the quadratic forms of `B` at the
deviations of a sample from a point `m` is the trace pairing of the scatter matrix with `B`,
plus the sample size times the quadratic form at the deviation of the sample mean from `m`. -/
theorem sum_matrixQuadraticForm_sub (x : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (B : Matrix d d ℝ) :
    ∑ i, matrixQuadraticForm B (x i - m) =
      (scatterMatrix x * B).trace +
        Fintype.card ι * matrixQuadraticForm B (finiteMean ℝ x - m) := by
  have hx : ∀ i, x i - m = (x i - finiteMean ℝ x) + (finiteMean ℝ x - m) := fun i ↦ by abel
  have htr : (scatterMatrix x * B).trace =
      ∑ i, matrixQuadraticForm B (x i - finiteMean ℝ x) := by
    rw [trace_mul_comm, scatterMatrix_eq_sum_vecMulVec, Matrix.mul_sum, trace_sum]
    simp_rw [mul_vecMulVec, trace_vecMulVec, matrixQuadraticForm_eq_dotProduct, dotProduct_comm]
  rw [htr]
  simp_rw [hx, matrixQuadraticForm_def, map_add, inner_add_left, inner_add_right]
  simp only [Finset.sum_add_distrib, ← sum_inner, ← inner_sum, ← map_sum,
    sum_sub_finiteMean, map_zero, inner_zero_right, inner_zero_left, add_zero, zero_add,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]

/-! ### The Gaussian negative log-likelihood -/

/-- The negative log-likelihood `(n / 2) log det C + (1 / 2) ∑ᵢ (xᵢ - m)ᵀ C⁻¹ (xᵢ - m)` of a
finite sample `x` of size `n` under the Gaussian law with mean `m` and covariance matrix `C`,
without the additive constant `(n d / 2) log (2 π)`. -/
noncomputable def gaussianNegLogLikelihood (x : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (C : Matrix d d ℝ) : ℝ :=
  Fintype.card ι / 2 * Real.log C.det + (∑ i, matrixQuadraticForm C⁻¹ (x i - m)) / 2

/-- The defining formula of the Gaussian negative log-likelihood. -/
theorem gaussianNegLogLikelihood_def (x : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (C : Matrix d d ℝ) :
    gaussianNegLogLikelihood x m C =
      Fintype.card ι / 2 * Real.log C.det + (∑ i, matrixQuadraticForm C⁻¹ (x i - m)) / 2 :=
  (rfl)

/-- The Gaussian negative log-likelihood, centered at the sample mean. -/
theorem gaussianNegLogLikelihood_eq (x : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (C : Matrix d d ℝ) :
    gaussianNegLogLikelihood x m C =
      Fintype.card ι / 2 * Real.log C.det + (scatterMatrix x * C⁻¹).trace / 2 +
        Fintype.card ι / 2 * matrixQuadraticForm C⁻¹ (finiteMean ℝ x - m) := by
  rw [gaussianNegLogLikelihood_def, sum_matrixQuadraticForm_sub]
  ring

/-- The comparison behind the Gaussian maximum likelihood estimator: for a sample with
positive definite scatter matrix, sample mean `a`, sample covariance `S` and a positive definite
`C`, the centered form of the negative log-likelihood at `(m, C)` dominates the one at `(a, S)`,
with equality only there. -/
private theorem gaussianNegLogLikelihood_aux (x : ι → EuclideanSpace ℝ d)
    (hS : (scatterMatrix x).PosDef) (m : EuclideanSpace ℝ d) {C : Matrix d d ℝ}
    (hC : C.PosDef) :
    gaussianNegLogLikelihood x (finiteMean ℝ x) ((Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) ≤
        gaussianNegLogLikelihood x m C ∧
      (gaussianNegLogLikelihood x (finiteMean ℝ x) ((Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) =
          gaussianNegLogLikelihood x m C ↔
        m = finiteMean ℝ x ∧ C = (Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- an empty sample: the scatter matrix `0` is positive definite only in dimension zero
    have hd : IsEmpty d := by
      by_contra hd
      rw [not_isEmpty_iff] at hd
      exact lt_irrefl (0 : ℝ) (by simpa using hS.det_pos)
    exact ⟨by simp [gaussianNegLogLikelihood_def],
      iff_of_true (by simp [gaussianNegLogLikelihood_def])
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set S := (Fintype.card ι : ℝ)⁻¹ • scatterMatrix x with hSdef
  have hSpos : S.PosDef := hS.smul (inv_pos.2 hn)
  have hs : scatterMatrix x = (Fintype.card ι : ℝ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hNLL (m : EuclideanSpace ℝ d) (C : Matrix d d ℝ) : gaussianNegLogLikelihood x m C =
      Fintype.card ι / 2 * (Real.log C.det + (S * C⁻¹).trace +
        matrixQuadraticForm C⁻¹ (finiteMean ℝ x - m)) := by
    rw [gaussianNegLogLikelihood_eq, hs, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have hSS : S * S⁻¹ = 1 := mul_nonsing_inv S ((isUnit_iff_isUnit_det S).1 hSpos.isUnit)
  have hcrit := hSpos.log_det_add_card_le_log_det_add_trace_mul_inv hC
  have hcrit_eq := hSpos.log_det_add_card_eq_log_det_add_trace_mul_inv_iff hC
  have hq := matrixQuadraticForm_nonneg hC.inv.posSemidef (finiteMean ℝ x - m)
  have hq0 : matrixQuadraticForm C⁻¹ (finiteMean ℝ x - m) = 0 ↔ m = finiteMean ℝ x := by
    rw [matrixQuadraticForm_eq_zero_iff hC.inv, sub_eq_zero, eq_comm]
  rw [hNLL, hNLL, sub_self, matrixQuadraticForm_zero_right, hSS, trace_one, add_zero]
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) (by positivity), ?_⟩
  rw [mul_right_inj' (by positivity), ← hq0, ← hcrit_eq]
  constructor
  · intro he
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    linarith

/-- **The Gaussian maximum likelihood estimator.** For a finite sample whose scatter matrix `A`
is positive definite, the Gaussian negative log-likelihood is minimized, over all means `m` and
all positive definite covariance matrices `C`, at the sample mean and the sample covariance
matrix `A / n`. -/
theorem gaussianNegLogLikelihood_finiteMean_le (x : ι → EuclideanSpace ℝ d)
    (hS : (scatterMatrix x).PosDef) (m : EuclideanSpace ℝ d) {C : Matrix d d ℝ}
    (hC : C.PosDef) :
    gaussianNegLogLikelihood x (finiteMean ℝ x) ((Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) ≤
      gaussianNegLogLikelihood x m C :=
  (gaussianNegLogLikelihood_aux x hS m hC).1

/-- **Uniqueness of the Gaussian maximum likelihood estimator.** For a finite sample
whose scatter matrix `A` is positive definite, the Gaussian negative log-likelihood at a mean `m`
and a positive definite covariance matrix `C` equals its minimum only if `m` is the sample mean
and `C` is the sample covariance matrix `A / n`. -/
theorem gaussianNegLogLikelihood_eq_iff (x : ι → EuclideanSpace ℝ d)
    (hS : (scatterMatrix x).PosDef) (m : EuclideanSpace ℝ d) {C : Matrix d d ℝ}
    (hC : C.PosDef) :
    gaussianNegLogLikelihood x (finiteMean ℝ x) ((Fintype.card ι : ℝ)⁻¹ • scatterMatrix x) =
        gaussianNegLogLikelihood x m C ↔
      m = finiteMean ℝ x ∧ C = (Fintype.card ι : ℝ)⁻¹ • scatterMatrix x :=
  (gaussianNegLogLikelihood_aux x hS m hC).2

end TauCeti
