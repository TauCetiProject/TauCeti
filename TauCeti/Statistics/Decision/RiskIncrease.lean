/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Decision.Risk.RiskIncrease
import Mathlib.Probability.Decision.Risk.Basic

/-!
# The value of an observation after garbling

The risk increase `ProbabilityTheory.riskIncrease ℓ P π` is what the observation of the experiment
`P` is worth in a Bayesian estimation problem: the Bayes risk without the observation minus the
Bayes risk with it. Processing the observation with a Markov kernel `η` splits this value in two
parts: what the processed observation is still worth, and what the processing has lost. This refines
the data processing inequality `ProbabilityTheory.riskIncrease_comp_le`.

The processing loses nothing when the original experiment can be recovered from the garbled one,
that is, when `ξ ∘ₖ η ∘ₖ P = P` for some Markov kernel `ξ`.

## Main statements

* `ProbabilityTheory.riskIncrease_eq_riskIncrease_comp_add`: the decomposition, for a Markov kernel.
* `ProbabilityTheory.bayesRisk_comp_eq_of_comp_comp_eq`,
  `ProbabilityTheory.riskIncrease_comp_eq_of_comp_comp_eq`: a garbling that can be undone changes
  neither the Bayes risk nor the risk increase.

## Provenance

`ProbabilityTheory.riskIncrease_eq_riskIncrease_comp_add` is adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`, Apache
2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/ForMathlib/Probability/Decision/Risk/RiskIncrease.lean` by Rémy Degenne, declaration
`riskIncrease_eq_sub_add_riskIncrease_comp`.
-/

public section

open MeasureTheory

open scoped ENNReal

namespace ProbabilityTheory

variable {Θ X X' Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace X']
  [MeasurableSpace Y]

/-- **What a garbling loses.** The risk increase of an experiment `P` is the risk increase of the
garbled experiment `η ∘ₖ P` plus the increase of the Bayes risk from `P` to `η ∘ₖ P`. The values may
be infinite. -/
theorem riskIncrease_eq_riskIncrease_comp_add (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) (π : Measure Θ)
    (η : Kernel X X') [IsMarkovKernel η] :
    riskIncrease ℓ P π =
      riskIncrease ℓ (η ∘ₖ P) π + (bayesRisk ℓ (η ∘ₖ P) π - bayesRisk ℓ P π) := by
  have h_discard : Kernel.discard X' ∘ₖ (η ∘ₖ P) = Kernel.discard X ∘ₖ P := by
    rw [← Kernel.comp_assoc, Kernel.comp_discard]
  have h_le : bayesRisk ℓ (η ∘ₖ P) π ≤ bayesRisk ℓ (Kernel.discard X ∘ₖ P) π :=
    h_discard ▸ bayesRisk_le_bayesRisk_comp ℓ (η ∘ₖ P) π (Kernel.discard X')
  rw [riskIncrease, riskIncrease, h_discard,
    tsub_add_tsub_cancel h_le (bayesRisk_le_bayesRisk_comp ℓ P π η)]

/-- A garbling that can be undone by a Markov kernel does not change the Bayes risk. -/
theorem bayesRisk_comp_eq_of_comp_comp_eq (ℓ : Θ → Y → ℝ≥0∞) {P : Kernel Θ X} (π : Measure Θ)
    {η : Kernel X X'} [IsMarkovKernel η] {ξ : Kernel X' X} [IsMarkovKernel ξ]
    (h : ξ ∘ₖ (η ∘ₖ P) = P) :
    bayesRisk ℓ (η ∘ₖ P) π = bayesRisk ℓ P π := by
  refine le_antisymm ?_ (bayesRisk_le_bayesRisk_comp ℓ P π η)
  simpa only [h] using bayesRisk_le_bayesRisk_comp ℓ (η ∘ₖ P) π ξ

/-- A garbling that can be undone by a Markov kernel does not change the risk increase. -/
theorem riskIncrease_comp_eq_of_comp_comp_eq (ℓ : Θ → Y → ℝ≥0∞) {P : Kernel Θ X} (π : Measure Θ)
    {η : Kernel X X'} [IsMarkovKernel η] {ξ : Kernel X' X} [IsMarkovKernel ξ]
    (h : ξ ∘ₖ (η ∘ₖ P) = P) :
    riskIncrease ℓ (η ∘ₖ P) π = riskIncrease ℓ P π := by
  rw [riskIncrease_eq_riskIncrease_comp_add ℓ P π η, bayesRisk_comp_eq_of_comp_comp_eq ℓ π h,
    tsub_self, add_zero]

end ProbabilityTheory
