/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.AdditiveNoise
public import TauCeti.Statistics.Bayes.Gaussian.Density
import TauCeti.MeasureTheory.Group.Prod.Translation

/-!
# Bayes' theorem for Gaussian noise

For an a.e. measurable observation map and Gaussian noise `N(0, Γ)` with positive definite `Γ`
and potential
`Φ(u; y) = ½ ⟪y - G u, Γ⁻¹ (y - G u)⟫`, the likelihood equals
`(2π)^{q/2} (det Γ)^{1/2}` times the noise density at `y - G u`. For a probability prior,
`0 < Z(y) ≤ 1` and the posterior is a probability measure for every `y`.

* `TauCeti.likelihood_gaussianPotential`: the Gaussian likelihood is a multiple of the Gaussian
  density expression at the residual, a probability density for positive definite `Γ`.
* `TauCeti.bayes_gaussianNoise`: **Bayes' theorem for Gaussian noise**.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  (2.26), p. 471, and Theorem 6.31, p. 544.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Springer, 2015, Theorem 6.6 and
  Lemma 6.7, p. 100.
-/

public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti

section GaussianNoise

open Probability ProbabilityTheory

variable {X κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For positive determinant, the Gaussian likelihood equals the Gaussian density expression
at the residual times the normalizing constant `(2π)^{q/2} (det Γ)^{1/2}`. When `Γ` is positive
definite, this expression is the density of `N(0, Γ)`. -/
theorem likelihood_gaussianPotential {Γ : Matrix κ κ ℝ} (hΓ : 0 < Γ.det)
    (G : X → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (u : X) :
    likelihood (gaussianPotential Γ G) y u =
      (ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2)))⁻¹ *
        multivariateGaussianPDF 0 Γ (y - G u) := by
  have hK := multivariateGaussianPDFReal_pos hΓ 0 0
  have hshift : multivariateGaussianPDFReal 0 Γ (y - G u) =
      multivariateGaussianPDFReal (G u) Γ y := by
    simp only [multivariateGaussianPDFReal_def, sub_zero]
  have hzero : multivariateGaussianPDFReal 0 Γ 0 =
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) := by
    simp [multivariateGaussianPDFReal_def]
  simp only [multivariateGaussianPDF_def]
  rw [← hzero, hshift,
    multivariateGaussianPDFReal_eq_mul_exp_gaussianPotential Γ G,
    ENNReal.ofReal_mul hK.le,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top,
    likelihood_def]

/-- **Bayes' theorem for Gaussian noise.** For a probability prior, an a.e. measurable observation
map `G`, noise `N(0, Γ)` with `Γ` positive definite and the Gaussian potential, `0 < Z(y) ≤ 1` and
the posterior is a probability measure for every `y`, and integrating its mass on `A` over data
in `B` gives the joint mass of `A × B`. For measurable `G`, measurability follows from
`measurable_bayesPosterior_apply_of_likelihood_eq`. -/
theorem bayes_gaussianNoise [MeasurableSpace X] (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (G : X → EuclideanSpace ℝ κ) (hG : AEMeasurable G μ₀) (Γ : Matrix κ κ ℝ) (hΓ : Γ.PosDef) :
    (∀ y, 0 < evidence μ₀ (gaussianPotential Γ G) y ∧ evidence μ₀ (gaussianPotential Γ G) y ≤ 1) ∧
      (∀ y, IsProbabilityMeasure (bayesPosterior μ₀ (gaussianPotential Γ G) y)) ∧
      ∀ (A : Set X) (B : Set (EuclideanSpace ℝ κ)),
        (μ₀.prod (multivariateGaussian 0 Γ)).map (fun p ↦ (p.1, G p.1 + p.2)) (A ×ˢ B) =
          ∫⁻ y in B, bayesPosterior μ₀ (gaussianPotential Γ G) y A
            ∂((μ₀.prod (multivariateGaussian 0 Γ)).map (fun p ↦ G p.1 + p.2)) := by
  have hm (y : EuclideanSpace ℝ κ) :
      AEMeasurable (likelihood (gaussianPotential Γ G) y) μ₀ := by
    refine (measurable_likelihood
      (measurable_gaussianPotential Γ hG.measurable_mk y)).aemeasurable.congr ?_
    filter_upwards [hG.ae_eq_mk] with u hu
    simp only [likelihood_def, gaussianPotential_def, hu]
  have hle (y : EuclideanSpace ℝ κ) : evidence μ₀ (gaussianPotential Γ G) y ≤ 1 :=
    (evidence_le_measure_univ (ae_of_all _ fun u ↦
      gaussianPotential_nonneg G u y hΓ.posSemidef)).trans_eq
      measure_univ
  refine ⟨fun y ↦ ⟨evidence_pos (NeZero.ne μ₀) (hm y), hle y⟩, fun y ↦ ?_, fun A B ↦ ?_⟩
  · exact (isProbabilityMeasure_bayesPosterior_iff (NeZero.ne μ₀) (hm y)).2
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hle y))
  rw [multivariateGaussian_eq_withDensity hΓ 0]
  have hρ := (measurable_multivariateGaussianPDF 0 Γ).aemeasurable (μ := volume)
  have hfin := ae_lintegral_sub_ne_top hG hρ
    (by rw [lintegral_multivariateGaussianPDF_eq_one hΓ]; exact ENNReal.one_ne_top)
  exact (setLIntegral_bayesPosterior_of_likelihood_eq hG hρ hfin
    (ae_of_all _ fun y ↦ ae_of_all _ fun u ↦ likelihood_gaussianPotential hΓ.det_pos G y u)
    A B).symm

end GaussianNoise

end TauCeti
