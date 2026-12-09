/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.Scatter

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.LogDet.TraceInequality

/-!
# The scatter matrix and the Gaussian likelihood of a finite sample

For a finite sample `x : ι → EuclideanSpace ℝ d` with mean `a` this file studies the *scatter
matrix* `A = ∑ᵢ (xᵢ - a) (xᵢ - a)ᵀ`, the matrix of the centered scatter operator
`TauCeti.centeredScatter` (the uncentered, normalized analogue is `TauCeti.sampleSecondMoment`),
and the *Gaussian negative log-likelihood*
`L(m, C) = (n / 2) log det C + (1 / 2) ∑ᵢ (xᵢ - m)ᵀ C⁻¹ (xᵢ - m)`
of a mean `m` and a covariance matrix `C`, where `n` is the sample size and the additive constant
`(n d / 2) log (2 π)` is dropped. Centering at the sample mean gives
`L(m, C) = (n / 2) log det C + (1 / 2) tr (A * C⁻¹) + (n / 2) (a - m)ᵀ C⁻¹ (a - m)`,
and the inequality `log det S + d ≤ log det C + tr (S * C⁻¹)` then shows that, when the scatter
matrix is positive definite, `L` has the unique minimizer `(a, A / n)` over all means and all
positive definite covariance matrices: the maximum likelihood estimator of a Gaussian sample.

## Main definitions

* `Matrix.matrixQuadraticForm A x`: the quadratic form `xᵀ A x` of a real square matrix.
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
  have hq := hC.inv.posSemidef.matrixQuadraticForm_nonneg (finiteMean ℝ x - m)
  have hq0 : matrixQuadraticForm C⁻¹ (finiteMean ℝ x - m) = 0 ↔ m = finiteMean ℝ x := by
    rw [hC.inv.matrixQuadraticForm_eq_zero_iff, sub_eq_zero, eq_comm]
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
