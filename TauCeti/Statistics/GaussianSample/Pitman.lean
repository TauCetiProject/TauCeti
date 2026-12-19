/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Statistics.Estimation.Pitman
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Likelihood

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

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] {v : ℝ≥0}

/-- As a function of location, the likelihood of a Gaussian sample is a positive multiple
of a Gaussian density centred at the sample mean. At zero variance both sides vanish
by the convention for `gaussianPDFReal`. -/
theorem exists_pos_prod_gaussianPDFReal_eq_mul_gaussianPDFReal [Nonempty ι]
    (v : ℝ≥0) (x : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, (∏ i, gaussianPDFReal 0 v (x i - u)) =
      c * gaussianPDFReal (finiteMean ℝ x) (v / Fintype.card ι) u := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨1, one_pos, fun u ↦ by simp [gaussianPDFReal_zero_var]⟩
  let a := (√(2 * π * v))⁻¹ ^ Fintype.card ι
  let b := √(2 * π * ((v : ℝ) / Fintype.card ι))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨a * exp (-(∑ i, (x i - finiteMean ℝ x) ^ 2) / (2 * v)) * b,
    by unfold a; positivity, fun u ↦ ?_⟩
  have hsplit :
      -(∑ i, (x i - u) ^ 2) / (2 * v) =
        -(∑ i, (x i - finiteMean ℝ x) ^ 2) / (2 * v) +
          -(u - finiteMean ℝ x) ^ 2 / (2 * ((v : ℝ) / Fintype.card ι)) := by
    rw [sum_sub_finiteMean_sq x u, sub_sq_comm (finiteMean ℝ x) u]
    field_simp
    ring
  simp only [gaussianPDFReal_sub, zero_add]
  rw [Probability.prod_gaussianPDFReal Finset.univ (fun _ ↦ u) x v, Finset.card_univ,
    hsplit, Real.exp_add, gaussianPDFReal_def, NNReal.coe_div, NNReal.coe_natCast]
  dsimp only [a]
  rw [mul_assoc (_ * _) b, mul_inv_cancel_left₀ hb.ne']
  exact (mul_assoc _ _ _).symm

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
  have hi := (Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := finiteMean ℝ x) hw (g := id)).mp IsGaussian.integrable_id
  simpa only [smul_eq_mul, id_eq, mul_comm, mul_left_comm, mul_assoc] using hi.const_mul c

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
    have hm := integral_id_gaussianReal (μ := finiteMean ℝ x) (v := v / Fintype.card ι)
    rw [integral_gaussianReal_eq_integral_smul hw] at hm
    simp only [smul_eq_mul] at hm
    simp_rw [heq, integral_const_mul, integral_gaussianPDFReal_eq_one _ hw, mul_one,
      mul_comm _ (c * _), mul_assoc, integral_const_mul, hm, mul_div_cancel_left₀ _ hc.ne']

end TauCeti
