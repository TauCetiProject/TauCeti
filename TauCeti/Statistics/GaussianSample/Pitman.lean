/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Statistics.Estimation.Pitman
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Likelihood
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The Pitman estimator for Gaussian samples

For a nonempty sample of size `n` with common Gaussian variance `v > 0`, the likelihood as a
function of location is proportional to the Gaussian density with mean the sample mean and
variance `v / n`. Thus the flat-prior posterior has a finite first moment for every sample,
and its mean, the Pitman estimator of location, is the sample mean.

This identifies the estimator in the minimum equivariant risk theorem
`TauCeti.pitmanEstimator_risk_zero_le_of_equivariant` for Gaussian location families.

## References

* M. J. Schervish, *Theory of Statistics* (1995), Theorem 6.10.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

open Probability

variable {ι : Type*} [Fintype ι] {v : ℝ≥0}

/-- For Gaussian noise of positive variance, every nonempty sample has integrable
likelihood and first moment and a strictly positive normalizing integral. -/
@[simp]
theorem pitmanGoodSet_gaussianPDFReal [Nonempty ι] (hv : v ≠ 0) :
    pitmanGoodSet (ι := ι) (gaussianPDFReal 0 v) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨c, hc, h⟩ := exists_pos_prod_gaussianPDFReal_eq_mul_gaussianPDFReal v x
  have hw : v / (Fintype.card ι : ℝ≥0) ≠ 0 := by positivity
  rw [mem_pitmanGoodSet]
  simp_rw [h, integral_const_mul, integral_gaussianPDFReal_eq_one _ hw, mul_one]
  refine ⟨?_, (integrable_gaussianPDFReal _ _).const_mul c, hc⟩
  simp_rw [mul_left_comm _ c]
  simpa only [Polynomial.eval_X] using
    (integrable_eval_mul_gaussianPDFReal (finiteMean ℝ x) (v / Fintype.card ι)
      Polynomial.X).const_mul c

/-- The Pitman estimator of Gaussian location is the sample mean. For the empty sample
both sides take the conventional value zero. -/
@[simp]
theorem pitmanEstimator_gaussianPDFReal (hv : v ≠ 0) (x : ι → ℝ) :
    pitmanEstimator (gaussianPDFReal 0 v) x = finiteMean ℝ x := by
  rw [pitmanEstimator_def]
  cases isEmpty_or_nonempty ι with
  | inl h => simp [finiteMean_of_isEmpty, Measure.real]
  | inr h =>
    obtain ⟨c, hc, heq⟩ := exists_pos_prod_gaussianPDFReal_eq_mul_gaussianPDFReal v x
    have hw : v / (Fintype.card ι : ℝ≥0) ≠ 0 := by positivity
    simp_rw [heq, mul_left_comm _ c, integral_const_mul, integral_mul_gaussianPDFReal _ hw,
      integral_gaussianPDFReal_eq_one _ hw, mul_one]
    exact mul_div_cancel_left₀ _ hc.ne'

end TauCeti
