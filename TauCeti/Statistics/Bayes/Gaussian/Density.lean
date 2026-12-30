/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Statistics.Bayes.Gaussian.Potential
public import TauCeti.Statistics.Bayes.Posterior

/-!
# Gaussian densities and observation potentials

The density expression at the observation factors into its value at the mean and
the exponential of the negative Gaussian potential. For positive determinant,
`TauCeti.likelihood_gaussianPotential` expresses the likelihood in terms of the density
expression at the residual.
-/

public section

open TauCeti.Probability

namespace TauCeti

section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The density expression for `N(G u, Γ)` at `y` is a constant times `exp (-Φ(u; y))`, with `Φ`
the Gaussian potential. -/
theorem multivariateGaussianPDFReal_eq_mul_exp_gaussianPotential {X : Type*}
    (Γ : Matrix κ κ ℝ)
    (G : X → EuclideanSpace ℝ κ) (u : X) (y : EuclideanSpace ℝ κ) :
    multivariateGaussianPDFReal (G u) Γ y =
      multivariateGaussianPDFReal 0 Γ 0 *
        Real.exp (-gaussianPotential Γ G u y) := by
  simp [multivariateGaussianPDFReal_def, gaussianPotential_def, neg_div]

end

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

end TauCeti
