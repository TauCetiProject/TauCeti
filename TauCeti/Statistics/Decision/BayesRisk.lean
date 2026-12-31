/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Algebra.Notation.Indicator

/-!
# Identities for the average risk and the Bayes risk

Two facts about Mathlib's average risk `ProbabilityTheory.avgRisk ℓ P κ π` and Bayes risk
`ProbabilityTheory.bayesRisk ℓ P π`, for a prior `π` which need not be a probability measure.

* The average risk is homogeneous in `π`, for every factor in `ℝ≥0∞`. The Bayes risk is homogeneous
  in `π` for every finite factor, if the space of answers is nonempty.
* For a jointly measurable loss with values in `{0, 1}`, the average risk of an estimator is the
  mass of the event that the loss is `1` under the joint measure of the parameter and the estimate,
  if the prior and the composition of the two kernels are s-finite.

## Main statements

* `ProbabilityTheory.avgRisk_smul_prior`: homogeneity of the average risk in the prior.
* `ProbabilityTheory.bayesRisk_smul_prior`: homogeneity of the Bayes risk in the prior, for a finite
  factor and a nonempty space of answers.
* `Measurable.avgRisk_eq_compProd_setOf_eq_one`: the average risk of a jointly measurable loss with
  values in `{0, 1}`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`Statlib/ForMathlib/Probability/Decision/Risk/Basic.lean`, declarations `avgRisk_smul_prior`,
`bayesRisk_smul_prior`, and `Statlib/ForMathlib/Probability/Decision/ZeroOneLoss.lean`,
declaration `avgRisk_eq_measure_of_mem_zero_one`, by Rémy Degenne.
-/

public section

open MeasureTheory Function

open scoped ENNReal

namespace ProbabilityTheory

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]

/-- The average risk is homogeneous in the prior, for every factor in `ℝ≥0∞`. -/
@[simp]
theorem avgRisk_smul_prior (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (κ : Kernel X Y) (π : Measure Θ)
    (c : ℝ≥0∞) : avgRisk ℓ P κ (c • π) = c * avgRisk ℓ P κ π := by
  simp [avgRisk]

/-- If the space of answers is nonempty, the Bayes risk is homogeneous in the prior for every finite
factor. -/
theorem bayesRisk_smul_prior [Nonempty Y] (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (π : Measure Θ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) : bayesRisk ℓ P (c • π) = c * bayesRisk ℓ P π := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · simp_rw [bayesRisk, avgRisk_smul_prior, ENNReal.mul_iInf_of_ne hc0 hc]

/-- For a jointly measurable loss with values in `{0, 1}`, the average risk of an estimator `κ` is
the mass of the event that the loss is `1` under the joint measure of the parameter and the
estimate. The prior `π` and the composed kernel `κ ∘ₖ P` are assumed to be s-finite, so that this
joint measure is their composition-product. -/
theorem _root_.Measurable.avgRisk_eq_compProd_setOf_eq_one {ℓ : Θ → Y → ℝ≥0∞}
    (hℓ : Measurable (uncurry ℓ)) (h01 : ∀ θ y, ℓ θ y = 0 ∨ ℓ θ y = 1) (P : Kernel Θ X)
    (κ : Kernel X Y) [IsSFiniteKernel (κ ∘ₖ P)] (π : Measure Θ) [SFinite π] :
    avgRisk ℓ P κ π = (π ⊗ₘ (κ ∘ₖ P)) {p | ℓ p.1 p.2 = 1} := by
  have h_meas : MeasurableSet {p : Θ × Y | ℓ p.1 p.2 = 1} := hℓ (measurableSet_singleton 1)
  have h_eq : uncurry ℓ = {p : Θ × Y | ℓ p.1 p.2 = 1}.indicator 1 :=
    Set.eq_indicator_one_of_eq_zero_or_eq_one fun p ↦ h01 p.1 p.2
  rw [← lintegral_indicator_one h_meas, ← h_eq, Measure.lintegral_compProd hℓ]
  simp [avgRisk]

end ProbabilityTheory
