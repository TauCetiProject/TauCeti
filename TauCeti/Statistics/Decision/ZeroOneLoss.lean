/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The 0–1 loss

For the problem of identifying a parameter `θ : Θ` exactly, the 0–1 loss of the answer `z : Θ` is
`0` if `θ = z` and `1` otherwise. Its expected value is the mass of the event that the answer is
wrong.

## Main definitions

* `TauCeti.zeroOneLoss θ z`: the 0–1 loss, with values in `ℝ≥0∞`.

## Main statements

* `MeasureTheory.Measure.lintegral_zeroOneLoss_left`: the expected loss of the answer `z`
  under a measure `ρ` on the parameters is `ρ {z}ᶜ`, if singletons are measurable.
* `MeasureTheory.Measure.lintegral_zeroOneLoss_right`: the expected loss at the parameter `θ`, if
  the answer has law `ρ`, is `ρ {θ}ᶜ`, if singletons are measurable.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/ForMathlib/Probability/Decision/ZeroOneLoss.lean` by Rémy Degenne.
-/

public section

open MeasureTheory Function Set

open scoped ENNReal

namespace TauCeti

variable {Θ : Type*}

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
  simp only [uncurry_def, zeroOneLoss_apply]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const measurable_const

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

end TauCeti
