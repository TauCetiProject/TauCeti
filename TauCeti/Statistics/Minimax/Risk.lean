/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Decision.Risk.Defs
import Mathlib.Probability.Kernel.Composition.CompMap

/-!
# Elementary comparisons for the minimax risk

Two facts about Mathlib's minimax risk `ProbabilityTheory.minimaxRisk ℓ P`, the infimum over
Markov kernels `κ` of the largest risk `⨆ θ, ∫⁻ y, ℓ θ y ∂((κ ∘ₖ P) θ)`. A part of a statistical
problem has at most the minimax risk of the whole problem, which transfers lower bounds from
subfamilies, and the largest risk of one nonrandomized estimator is an upper bound.

## Main results

* `ProbabilityTheory.minimaxRisk_le_minimaxRisk_of_forall_exists`: monotonicity in the family of
  laws and in the loss.
* `ProbabilityTheory.minimaxRisk_le_iSup_lintegral`: the upper bound by a measurable estimator.
-/

public section

open MeasureTheory

open scoped ENNReal

namespace ProbabilityTheory

variable {Θ Θ' X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Θ'] [MeasurableSpace X]
  [MeasurableSpace Y]

/-- **The minimax risk is monotone in the statistical problem.** If every law `P' θ'` is one of
the laws `P θ`, with a loss that is at most the loss at `θ`, then the minimax risk of the problem
`(ℓ', P')` is at most that of `(ℓ, P)`. -/
theorem minimaxRisk_le_minimaxRisk_of_forall_exists {ℓ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X}
    {ℓ' : Θ' → Y → ℝ≥0∞} {P' : Kernel Θ' X} (h : ∀ θ', ∃ θ, P' θ' = P θ ∧ ℓ' θ' ≤ ℓ θ) :
    minimaxRisk ℓ' P' ≤ minimaxRisk ℓ P := by
  refine iInf₂_mono fun κ _ ↦ iSup_le fun θ' ↦ ?_
  obtain ⟨θ, hP, hℓ⟩ := h θ'
  refine le_trans ?_ (le_iSup (fun θ ↦ ∫⁻ y, ℓ θ y ∂((κ ∘ₖ P) θ)) θ)
  rw [Kernel.comp_apply, Kernel.comp_apply, hP]
  exact lintegral_mono hℓ

/-- **The minimax risk is at most the largest risk of a nonrandomized estimator** `f`. -/
theorem minimaxRisk_le_iSup_lintegral (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) {f : X → Y}
    (hf : Measurable f) : minimaxRisk ℓ P ≤ ⨆ θ, ∫⁻ x, ℓ θ (f x) ∂(P θ) := by
  refine iInf₂_le_of_le (Kernel.deterministic f hf) inferInstance (iSup_mono fun θ ↦ ?_)
  rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hf]
  exact lintegral_map_le _ hf.aemeasurable

end ProbabilityTheory
