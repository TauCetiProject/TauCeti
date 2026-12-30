/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Statistics.Bayes.Gaussian.Potential

/-!
# Gaussian densities and observation potentials

The density expression at the observation factors into its value at the mean and
the exponential of the negative Gaussian potential.
-/

public section

open TauCeti.Probability

namespace TauCeti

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

end TauCeti
