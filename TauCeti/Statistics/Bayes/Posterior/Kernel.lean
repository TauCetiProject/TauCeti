/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Statistics.Bayes.Posterior
import TauCeti.Probability.Kernel.Posterior

/-!
# Posterior of a dominated observation kernel

For a likelihood proportional to a kernel density, the normalized weighted prior agrees
almost everywhere with Mathlib's posterior kernel under the observation law.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace TauCeti

/-- If the likelihood is proportional to the density of a finite observation kernel,
the Bayesian inverse problem posterior agrees almost everywhere with the kernel posterior. -/
theorem bayesPosterior_ae_eq_posterior_of_likelihood_eq
    {X E : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace E]
    {μ₀ : Measure X} [IsFiniteMeasure μ₀] {ν : Measure E} [SFinite ν]
    {κ : Kernel X E} [IsFiniteKernel κ] {ℓ : X → E → ℝ≥0∞} {Φ : X → E → ℝ} {c : E → ℝ≥0∞}
    (hℓ : AEMeasurable (Function.uncurry ℓ) (μ₀.prod ν))
    (hκ : ∀ᵐ u ∂μ₀, κ u = ν.withDensity (ℓ u))
    (hΦ : ∀ᵐ y ∂(κ ∘ₘ μ₀), ∀ᵐ u ∂μ₀, likelihood Φ y u = c y * ℓ u y) :
    bayesPosterior μ₀ Φ =ᵐ[κ ∘ₘ μ₀] posterior κ μ₀ := by
  filter_upwards [posterior_ae_eq_smul_withDensity hℓ hκ, hΦ] with y hy hmatch
  rw [bayesPosterior_eq_smul_withDensity_of_likelihood_eq hmatch, hy.2.2,
    withDensity_apply _ .univ, restrict_univ]

end TauCeti
