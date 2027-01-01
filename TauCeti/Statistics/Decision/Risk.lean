/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Probability.Decision.Risk.Basic

/-!
# Average risks as integrals, and risks for bounded losses

A prior `π` and an experiment `P : Kernel Θ X` determine the joint law `π ⊗ₘ P` of the parameter and
the observation. For a jointly measurable loss, the average risk of an estimator is the integral of
its conditional expected loss for this joint law. For a bounded loss, a finite kernel `P` and a
finite prior, the average risks are finite. If moreover the action space is nonempty, the Bayes risk
is finite, and its real value is the greatest lower bound of the real average risks of the
estimators. If the action space is empty and the observation space is not, there is no estimator and
the Bayes risk is `∞`.

## Main statements

* `Measurable.avgRisk_eq_lintegral_compProd`: for a jointly measurable loss, the average risk is an
  integral for the joint law.
* `TauCeti.toReal_avgRisk_mem_unitInterval`, `TauCeti.toReal_bayesRisk_mem_unitInterval`: for a loss
  bounded by `1`, a Markov kernel `P` and a probability prior, the real numbers
  `(avgRisk ℓ P κ π).toReal` and `(bayesRisk ℓ P π).toReal` lie in `[0, 1]`.
* `TauCeti.isGLB_range_toReal_avgRisk`: for a bounded loss and a nonempty action space, the real
  Bayes risk is the greatest lower bound of the real average risks.

## Provenance

`Measurable.lintegral_loss` and `Measurable.avgRisk_eq_lintegral_compProd` are adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne, file
`Statlib/ForMathlib/Probability/Decision/Risk/Basic.lean` by Rémy Degenne.
-/

public section

open MeasureTheory ProbabilityTheory Function Set unitInterval
open scoped ENNReal NNReal

namespace TauCeti

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {ℓ : Θ → Y → ℝ≥0∞}

/-! ### Average risks as integrals for the joint law -/

/-- If the loss `ℓ` is jointly measurable, the conditional expected loss `∫⁻ y, ℓ θ y ∂κ x` of an
estimator `κ` is a measurable function of the parameter `θ` and the observation `x`. -/
theorem _root_.Measurable.lintegral_loss (hℓ : Measurable (uncurry ℓ)) (κ : Kernel X Y)
    [IsSFiniteKernel κ] : Measurable fun z : Θ × X ↦ ∫⁻ y, ℓ z.1 y ∂κ z.2 := by
  simpa [Kernel.prodMkLeft_apply] using
    (hℓ.comp (measurable_fst.fst.prodMk measurable_snd)).lintegral_kernel_prod_right'
      (κ := Kernel.prodMkLeft Θ κ)

/-- If the loss is jointly measurable, the average risk of an estimator is the integral of its
conditional expected loss for the joint law `π ⊗ₘ P` of the parameter and the observation. -/
theorem _root_.Measurable.avgRisk_eq_lintegral_compProd (hℓ : Measurable (uncurry ℓ))
    (P : Kernel Θ X) [IsSFiniteKernel P] (κ : Kernel X Y) [IsSFiniteKernel κ]
    (π : Measure Θ) [SFinite π] :
    avgRisk ℓ P κ π = ∫⁻ z, ∫⁻ y, ℓ z.1 y ∂κ z.2 ∂(π ⊗ₘ P) := by
  rw [avgRisk, Measure.lintegral_compProd (hℓ.lintegral_loss κ)]
  congr with θ
  rw [Kernel.lintegral_comp _ _ _ hℓ.of_uncurry_left]

/-! ### Bounded losses -/

/-- For a loss bounded by `1`, the real average risk `(avgRisk ℓ P κ π).toReal` of an estimator lies
in `[0, 1]`. -/
theorem toReal_avgRisk_mem_unitInterval (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) (P : Kernel Θ X)
    [IsMarkovKernel P] (κ : Kernel X Y) [IsMarkovKernel κ] (π : Measure Θ)
    [IsProbabilityMeasure π] : (avgRisk ℓ P κ π).toReal ∈ I :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top
    (avgRisk_le_mul P κ π (C := 1) (by simpa))⟩

/-- For a loss bounded by `1`, the real number `(bayesRisk ℓ P π).toReal` lies in `[0, 1]`. The
action space `Y` may be empty: then the Bayes risk is `∞`, or `0` if `X` is also empty, and its real
value is `0`. -/
theorem toReal_bayesRisk_mem_unitInterval (hℓ1 : ∀ θ y, ℓ θ y ≤ 1) (P : Kernel Θ X)
    [IsMarkovKernel P] (π : Measure Θ) [IsProbabilityMeasure π] :
    (bayesRisk ℓ P π).toReal ∈ I := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · rcases isEmpty_or_nonempty X with hX | hX <;> simp
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top
    (bayesRisk_le_mul P π (C := 1) (by simpa))⟩

/-- For a nonempty action space, a bounded loss, a finite kernel and a finite prior, the real Bayes
risk is the greatest lower bound of the real average risks of the estimators. No estimator need
attain it. -/
theorem isGLB_range_toReal_avgRisk [Nonempty Y] {C : ℝ≥0} (hℓC : ∀ θ y, ℓ θ y ≤ C)
    (P : Kernel Θ X) [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π] :
    IsGLB (range fun κ : {κ : Kernel X Y // IsMarkovKernel κ} ↦ (avgRisk ℓ P κ π).toReal)
      (bayesRisk ℓ P π).toReal := by
  have hle (κ : {κ : Kernel X Y // IsMarkovKernel κ}) : avgRisk ℓ P κ π ≠ ∞ := by
    have := κ.property
    exact ne_top_of_le_ne_top (by finiteness [P.bound_ne_top, κ.val.bound_ne_top])
      (avgRisk_le_mul' P κ.val π hℓC)
  rw [bayesRisk, iInf_subtype', ENNReal.toReal_iInf hle]
  exact isGLB_ciInf ⟨0, by rintro _ ⟨κ, rfl⟩; exact ENNReal.toReal_nonneg⟩

end TauCeti
