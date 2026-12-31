/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Decision.BayesEstimator
import Mathlib.Probability.Decision.Risk.Basic
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.Probability.Kernel.Mode
import TauCeti.Probability.Kernel.Posterior

/-!
# Argmin estimators and the Bayes risk from densities

In a Bayesian estimation problem with loss `ℓ : Θ → Y → ℝ≥0∞`, experiment `P : Kernel Θ X` and
prior `π`, the Bayes risk is at least
`∫⁻ x, ⨅ y, ∫⁻ θ, ℓ θ y ∂(P†π) x ∂(P ∘ₘ π)`, the average over the observation of the least posterior
expected loss. Mathlib proves that this bound is attained when the problem has an argmin estimator
(`ProbabilityTheory.HasArgminEstimator`), that is, when an action of least posterior expected loss
can be chosen measurably in the observation.

This file decides when such an estimator exists for a countable nonempty set of actions. For such a
set of actions and a jointly measurable loss, it shows that the Bayes risk equals the bound whether
or not the infimum is attained. It also writes the bound with the densities of the sampling laws
`P θ` with respect to the marginal law `P ∘ₘ π`, without the posterior kernel.

## Main statements

* `ProbabilityTheory.avgRisk_deterministic_eq_lintegral_posterior`: the average risk of a
  nonrandomized estimator from the posterior.
* `ProbabilityTheory.hasArgminEstimator_iff`: for a countable nonempty set of actions and a loss
  measurable in the parameter, an argmin estimator exists if and only if the least posterior
  expected loss is attained at almost every observation. This always holds for a finite nonempty set
  of actions (`ProbabilityTheory.hasArgminEstimator_of_finite`).
* `ProbabilityTheory.bayesRisk_eq_lintegral_iInf_posterior`: for a countable nonempty set of
  actions and a jointly measurable loss, the Bayes risk is the average least posterior expected
  loss, whether or not it is attained.
* `ProbabilityTheory.lintegral_iInf_posterior_eq_lintegral_iInf_rnDeriv`: the average least
  posterior expected loss in terms of densities, when `P θ ≪ P ∘ₘ π` for almost every `θ`. The
  version `ProbabilityTheory.lintegral_iInf_posterior_eq_lintegral_iInf_rnDeriv_of_countable` is for
  a countable parameter space, where the absolute continuity for almost every `θ` is automatic.
* `ProbabilityTheory.HasArgminEstimator.bayesRisk_eq_lintegral_rnDeriv`,
  `ProbabilityTheory.HasArgminEstimator.bayesRisk_eq_lintegral_rnDeriv_of_countable`: the Bayes risk
  from the densities.
* `ProbabilityTheory.Kernel.exists_measurable_forall_mul_rnDeriv_le`: on a countable parameter
  space, a maximum a posteriori estimator exists: a measurable choice of a parameter `z` that
  maximizes the prior mass of `z` times the Radon–Nikodym derivative of `P z` with respect to
  `P ∘ₘ π`. This derivative is a density of `P z` if the prior mass of `z` is positive, and the
  product vanishes otherwise.

## Provenance

`ProbabilityTheory.HasArgminEstimator.bayesRisk_eq_lintegral_rnDeriv` and its version for a
countable parameter space are adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/ForMathlib/Probability/Decision/BayesEstimator.lean` by Rémy Degenne and Lorenzo Luccioli,
declarations of the same names; that file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds). The maximum a posteriori estimator is adapted
from `hasArgminEstimator_zeroOneLoss` in
`Statlib/ForMathlib/Probability/Decision/ZeroOneLoss.lean`, same commit and licence, Copyright (c)
2026 Rémy Degenne, by Rémy Degenne.
-/

public section

open MeasureTheory Function

open scoped ENNReal

namespace ProbabilityTheory

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Θ] [Nonempty Θ] {ℓ : Θ → Y → ℝ≥0∞} {P : Kernel Θ X} [IsFiniteKernel P]
  {π : Measure Θ} [IsFiniteMeasure π]

/-- The average risk of the nonrandomized estimator `f` is the average over the observation `x` of
the posterior expected loss of the action `f x`. -/
theorem avgRisk_deterministic_eq_lintegral_posterior (hℓ : Measurable (uncurry ℓ)) {f : X → Y}
    (hf : Measurable f) :
    avgRisk ℓ P (Kernel.deterministic f hf) π =
      ∫⁻ x, ∫⁻ θ, ℓ θ (f x) ∂(P†π) x ∂(P ∘ₘ π) := by
  rw [avgRisk_eq_lintegral_lintegral_lintegral hℓ]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.lintegral_deterministic' _ (by fun_prop)]

/-! ### Finitely and countably many actions -/

section CountableAction

variable [Countable Y]

/-- For a countable nonempty set of actions and a loss measurable in the parameter, the estimation
problem has an argmin estimator if and only if at almost every observation some action attains the
least posterior expected loss. -/
theorem hasArgminEstimator_iff [Nonempty Y] (hℓ : ∀ y, Measurable fun θ ↦ ℓ θ y) :
    HasArgminEstimator ℓ P π ↔
      ∀ᵐ x ∂(P ∘ₘ π), ∃ y, ∫⁻ θ, ℓ θ y ∂(P†π) x = ⨅ z, ∫⁻ θ, ℓ θ z ∂(P†π) x := by
  refine ⟨fun ⟨f, hf⟩ ↦ hf.property.mono fun x hx ↦ ⟨f x, hx⟩, fun h ↦ ?_⟩
  have hg (y : Y) : Measurable fun x ↦ ∫⁻ θ, ℓ θ y ∂(P†π) x :=
    (hℓ y).lintegral_kernel
  -- Glue the constant actions along the sets of observations at which they are optimal.
  obtain ⟨f, hf, hfS⟩ := TauCeti.exists_measurable_eq_of_mem_iUnion
    (S := fun y ↦ {x | ∫⁻ θ, ℓ θ y ∂(P†π) x = ⨅ z, ∫⁻ θ, ℓ θ z ∂(P†π) x}) (f := fun y _ ↦ y)
    (fun y ↦ measurableSet_eq_fun (hg y) (.iInf hg)) fun _ ↦ measurable_const
  refine ⟨f, hf, h.mono fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hfy⟩ := hfS x (Set.mem_iUnion.2 hx)
  rw [hfy]
  exact hy

/-- **The Bayes risk for countably many actions.** For a countable nonempty set of actions and a
jointly measurable loss, the Bayes risk is the average over the observation of the least posterior
expected loss. The infimum over the actions need not be attained, so the problem need not have an
argmin estimator. -/
theorem bayesRisk_eq_lintegral_iInf_posterior [Nonempty Y] (hℓ : Measurable (uncurry ℓ)) :
    bayesRisk ℓ P π = ∫⁻ x, ⨅ y, ∫⁻ θ, ℓ θ y ∂(P†π) x ∂(P ∘ₘ π) := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (lintegral_iInf_posterior_le_bayesRisk hℓ P π)
  have hg (y : Y) : Measurable fun x ↦ ∫⁻ θ, ℓ θ y ∂(P†π) x :=
    Measurable.lintegral_kernel (by fun_prop)
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (measure_ne_top (P ∘ₘ π) Set.univ) (ENNReal.coe_pos.2 hε).ne'
  have h (x : X) : ∃ y, ∫⁻ θ, ℓ θ y ∂(P†π) x ≤ (⨅ z, ∫⁻ θ, ℓ θ z ∂(P†π) x) + δ := by
    rcases eq_or_ne (⨅ z, ∫⁻ θ, ℓ θ z ∂(P†π) x) ∞ with hx | hx
    · exact ⟨Classical.arbitrary Y, by simp [hx]⟩
    · exact (exists_lt_of_ciInf_lt
        (ENNReal.lt_add_right hx (ENNReal.coe_pos.2 hδ).ne')).imp fun _ ↦ le_of_lt
  -- Glue the constant actions along the sets of observations at which they are optimal up to `δ`.
  obtain ⟨f, hf, hfS⟩ := TauCeti.exists_measurable_eq_of_mem_iUnion
    (S := fun y ↦ {x | ∫⁻ θ, ℓ θ y ∂(P†π) x ≤ (⨅ z, ∫⁻ θ, ℓ θ z ∂(P†π) x) + δ})
    (f := fun y _ ↦ y) (fun y ↦ measurableSet_le (hg y) ((Measurable.iInf hg).add_const _))
    fun _ ↦ measurable_const
  have hfle (x : X) : ∫⁻ θ, ℓ θ (f x) ∂(P†π) x ≤ (⨅ z, ∫⁻ θ, ℓ θ z ∂(P†π) x) + δ := by
    obtain ⟨y, hy, hfy⟩ := hfS x (Set.mem_iUnion.2 (h x))
    rw [hfy]
    exact hy
  calc bayesRisk ℓ P π
      ≤ avgRisk ℓ P (Kernel.deterministic f hf) π := bayesRisk_le_avgRisk _ _ _ _
    _ = ∫⁻ x, ∫⁻ θ, ℓ θ (f x) ∂(P†π) x ∂(P ∘ₘ π) :=
        avgRisk_deterministic_eq_lintegral_posterior hℓ hf
    _ ≤ ∫⁻ x, ((⨅ y, ∫⁻ θ, ℓ θ y ∂(P†π) x) + δ) ∂(P ∘ₘ π) := lintegral_mono hfle
    _ = (∫⁻ x, ⨅ y, ∫⁻ θ, ℓ θ y ∂(P†π) x ∂(P ∘ₘ π)) + δ * (P ∘ₘ π) Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ (∫⁻ x, ⨅ y, ∫⁻ θ, ℓ θ y ∂(P†π) x ∂(P ∘ₘ π)) + ε := by gcongr

end CountableAction

/-- For a finite nonempty set of actions and a loss measurable in the parameter, the estimation
problem has an argmin estimator. -/
theorem hasArgminEstimator_of_finite [Finite Y] [Nonempty Y]
    (hℓ : ∀ y, Measurable fun θ ↦ ℓ θ y) :
    HasArgminEstimator ℓ P π :=
  (hasArgminEstimator_iff hℓ).2 <| ae_of_all _ fun _ ↦ exists_eq_ciInf_of_finite

/-! ### The Bayes risk from densities -/

omit [MeasurableSpace Y] in
/-- If `P θ ≪ P ∘ₘ π` for almost every `θ`, the average least posterior expected loss can be
computed from the densities of the laws `P θ` with respect to the marginal law `P ∘ₘ π`, in their
jointly measurable version `P.rnDeriv (Kernel.const Θ (P ∘ₘ π))`. -/
theorem lintegral_iInf_posterior_eq_lintegral_iInf_rnDeriv
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (ℓ : Θ → Y → ℝ≥0∞)
    (h_ac : ∀ᵐ θ ∂π, P θ ≪ P ∘ₘ π) :
    ∫⁻ x, ⨅ y, ∫⁻ θ, ℓ θ y ∂(P†π) x ∂(P ∘ₘ π) =
      ∫⁻ x, ⨅ y, ∫⁻ θ, P.rnDeriv (Kernel.const Θ (P ∘ₘ π)) θ x * ℓ θ y ∂π ∂(P ∘ₘ π) := by
  refine lintegral_congr_ae ?_
  filter_upwards [posterior_eq_withDensity h_ac] with x hx
  have h_meas : Measurable fun θ ↦ P.rnDeriv (Kernel.const Θ (P ∘ₘ π)) θ x :=
    (Kernel.measurable_rnDeriv _ _).comp (measurable_id.prodMk measurable_const)
  -- The density is finite almost everywhere because its integral is the mass of the posterior.
  have h_fin : ∀ᵐ θ ∂π, P.rnDeriv (Kernel.const Θ (P ∘ₘ π)) θ x < ∞ := by
    refine ae_lt_top h_meas (isFiniteMeasure_withDensity_iff.1 ?_)
    rw [← hx]
    infer_instance
  refine iInf_congr fun y ↦ ?_
  rw [hx, lintegral_withDensity_eq_lintegral_mul_non_measurable _ h_meas h_fin]
  simp only [Pi.mul_apply]

omit [MeasurableSpace Y] in
/-- On a countable parameter space, the average least posterior expected loss can be computed from
the Radon–Nikodym derivatives of the laws `P θ` with respect to the marginal law `P ∘ₘ π`. They are
densities of `P θ` for almost every `θ`, namely for every `θ` of positive prior mass. -/
theorem lintegral_iInf_posterior_eq_lintegral_iInf_rnDeriv_of_countable [Countable Θ]
    (ℓ : Θ → Y → ℝ≥0∞) (P : Kernel Θ X) [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π] :
    ∫⁻ x, ⨅ y, ∫⁻ θ, ℓ θ y ∂(P†π) x ∂(P ∘ₘ π) =
      ∫⁻ x, ⨅ y, ∫⁻ θ, (P θ).rnDeriv (P ∘ₘ π) x * ℓ θ y ∂π ∂(P ∘ₘ π) := by
  refine lintegral_congr_ae ?_
  filter_upwards [posterior_eq_withDensity_of_countable P π] with x hx
  refine iInf_congr fun y ↦ ?_
  rw [hx, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _)]
  simp only [Pi.mul_apply]

/-- **The Bayes risk from densities.** If the estimation problem has an argmin estimator and
`P θ ≪ P ∘ₘ π` for almost every `θ`, the Bayes risk is the average over the observation of the least
expected loss under the prior weighted by the densities of the laws `P θ` with respect to the
marginal law `P ∘ₘ π`. -/
theorem HasArgminEstimator.bayesRisk_eq_lintegral_rnDeriv
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (h : HasArgminEstimator ℓ P π)
    (hℓ : Measurable (uncurry ℓ)) (h_ac : ∀ᵐ θ ∂π, P θ ≪ P ∘ₘ π) :
    bayesRisk ℓ P π =
      ∫⁻ x, ⨅ y, ∫⁻ θ, P.rnDeriv (Kernel.const Θ (P ∘ₘ π)) θ x * ℓ θ y ∂π ∂(P ∘ₘ π) := by
  rw [h.bayesRisk_eq hℓ, lintegral_iInf_posterior_eq_lintegral_iInf_rnDeriv ℓ h_ac]

/-- **The Bayes risk from densities, on a countable parameter space.** If the estimation problem has
an argmin estimator, the Bayes risk is the average over the observation of the least expected loss
under the prior weighted by the Radon–Nikodym derivatives of the laws `P θ` with respect to the
marginal law `P ∘ₘ π`. They are densities of `P θ` for every `θ` of positive prior mass. -/
theorem HasArgminEstimator.bayesRisk_eq_lintegral_rnDeriv_of_countable [Countable Θ]
    (h : HasArgminEstimator ℓ P π) (hℓ : Measurable (uncurry ℓ)) :
    bayesRisk ℓ P π =
      ∫⁻ x, ⨅ y, ∫⁻ θ, (P θ).rnDeriv (P ∘ₘ π) x * ℓ θ y ∂π ∂(P ∘ₘ π) := by
  rw [h.bayesRisk_eq hℓ, lintegral_iInf_posterior_eq_lintegral_iInf_rnDeriv_of_countable]

/-! ### Maximum a posteriori estimators -/

/-- **Existence of a maximum a posteriori estimator.** On a countable parameter space, there is a
measurable function `f` of the observation such that, at almost every observation `x`, the parameter
`f x` maximizes over `z` the prior mass of `z` times the Radon–Nikodym derivative at `x` of `P z`
with respect to the marginal law `P ∘ₘ π`. For `z` of positive prior mass, this derivative is a
density of `P z`; for `z` of zero prior mass, `P z` need not be absolutely continuous with respect
to `P ∘ₘ π`, and the product vanishes. -/
theorem Kernel.exists_measurable_forall_mul_rnDeriv_le [Countable Θ] (P : Kernel Θ X)
    [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π] :
    ∃ f : X → Θ, Measurable f ∧ ∀ᵐ x ∂(P ∘ₘ π), ∀ z,
      π {z} * (P z).rnDeriv (P ∘ₘ π) x ≤ π {f x} * (P (f x)).rnDeriv (P ∘ₘ π) x := by
  obtain ⟨f, hf, hfle⟩ := (P†π).exists_measurable_forall_singleton_le
  refine ⟨f, hf, ?_⟩
  filter_upwards [P.ae_forall_posterior_apply_singleton_eq_mul_rnDeriv π] with x hx z
  simpa only [hx] using hfle x z

end ProbabilityTheory
