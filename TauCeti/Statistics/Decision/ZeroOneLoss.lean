/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Decision.BayesRisk

/-!
# The 0–1 loss

For the problem of identifying a parameter `θ : Θ` exactly, the 0–1 loss of the answer `z : Θ` is
`0` if `θ = z` and `1` otherwise. If equality in `Θ` is measurable, and the prior and the
composition of the observation kernel with the estimator are s-finite, the average risk of the
estimator for this loss is the mass of the event that its answer is wrong. This mass is a
probability if the prior is a probability measure and the kernels are Markov.

## Main definitions

* `TauCeti.zeroOneLoss θ z`: the 0–1 loss, with values in `ℝ≥0∞`.

## Main statements

* `MeasureTheory.Measure.lintegral_zeroOneLoss_left`: the expected loss of the answer `z`
  under a measure `ρ` on the parameters is `ρ {z}ᶜ`, if singletons are measurable.
* `ProbabilityTheory.Kernel.avgRisk_zeroOneLoss`: if equality in `Θ` is measurable, and the prior
  and the composed kernel are s-finite, the average risk is the mass of `{p | p.1 ≠ p.2}` under the
  joint measure of the parameter and the answer.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/ForMathlib/Probability/Decision/ZeroOneLoss.lean` by Rémy Degenne.
-/

public section

open MeasureTheory ProbabilityTheory Function Set

open scoped ENNReal

namespace TauCeti

variable {Θ X : Type*}

open Classical in
/-- The 0–1 loss: `0` if the answer `z` is the parameter `θ`, and `1` otherwise. -/
noncomputable def zeroOneLoss (θ z : Θ) : ℝ≥0∞ := if θ = z then 0 else 1

theorem zeroOneLoss_apply [DecidableEq Θ] (θ z : Θ) :
    zeroOneLoss θ z = if θ = z then 0 else 1 := by
  simp [zeroOneLoss]

@[simp]
theorem zeroOneLoss_self (θ : Θ) : zeroOneLoss θ θ = 0 := by simp [zeroOneLoss]

@[simp]
theorem zeroOneLoss_of_ne {θ z : Θ} (h : θ ≠ z) : zeroOneLoss θ z = 1 := by simp [zeroOneLoss, h]

@[simp]
theorem zeroOneLoss_eq_zero_iff {θ z : Θ} : zeroOneLoss θ z = 0 ↔ θ = z := by simp [zeroOneLoss]

@[simp]
theorem zeroOneLoss_eq_one_iff {θ z : Θ} : zeroOneLoss θ z = 1 ↔ θ ≠ z := by simp [zeroOneLoss]

theorem zeroOneLoss_comm (θ z : Θ) : zeroOneLoss θ z = zeroOneLoss z θ := by
  by_cases h : θ = z <;> simp [zeroOneLoss, h, Ne.symm]

@[simp]
theorem zeroOneLoss_le_one (θ z : Θ) : zeroOneLoss θ z ≤ 1 := by
  by_cases h : θ = z <;> simp [zeroOneLoss, h]

variable [MeasurableSpace Θ]

/-- If equality in `Θ` is measurable, the 0–1 loss is jointly measurable. -/
@[fun_prop]
theorem measurable_uncurry_zeroOneLoss [MeasurableEq Θ] :
    Measurable (uncurry (zeroOneLoss (Θ := Θ))) := by
  classical
  exact Measurable.ite measurableSet_diagonal measurable_const measurable_const

/-- The expected 0–1 loss of the answer `z` when the parameter has law `ρ`, if singletons are
measurable. -/
@[simp]
theorem _root_.MeasureTheory.Measure.lintegral_zeroOneLoss_left [MeasurableSingletonClass Θ]
    (ρ : Measure Θ) (z : Θ) :
    ∫⁻ θ, zeroOneLoss θ z ∂ρ = ρ {z}ᶜ := by
  rw [← lintegral_indicator_one (measurableSet_singleton z).compl]
  refine lintegral_congr fun θ ↦ ?_
  by_cases h : θ = z <;> simp [zeroOneLoss, h]

/-- The expected 0–1 loss at the parameter `θ` when the answer has law `ρ`, if singletons are
measurable. -/
@[simp]
theorem _root_.MeasureTheory.Measure.lintegral_zeroOneLoss_right [MeasurableSingletonClass Θ]
    (ρ : Measure Θ) (θ : Θ) :
    ∫⁻ z, zeroOneLoss θ z ∂ρ = ρ {θ}ᶜ := by
  simp_rw [zeroOneLoss_comm θ, Measure.lintegral_zeroOneLoss_left]

/-- If equality in `Θ` is measurable, and the prior `π` and the composed kernel `κ ∘ₖ P` are
s-finite, the average risk of the estimator `κ` for the 0–1 loss is the mass of the event that the
parameter and the answer differ, under their joint measure. -/
theorem _root_.ProbabilityTheory.Kernel.avgRisk_zeroOneLoss [MeasurableSpace X] [MeasurableEq Θ]
    (P : Kernel Θ X) (κ : Kernel X Θ) [IsSFiniteKernel (κ ∘ₖ P)] (π : Measure Θ) [SFinite π] :
    avgRisk zeroOneLoss P κ π = (π ⊗ₘ (κ ∘ₖ P)) {p | p.1 ≠ p.2} := by
  simpa using measurable_uncurry_zeroOneLoss.avgRisk_eq_compProd_setOf_eq_one
    (fun θ z ↦ by simp [em]) P κ π

end TauCeti
