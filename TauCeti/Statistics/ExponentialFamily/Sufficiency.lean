/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.ExponentialFamily.Basic
public import TauCeti.Statistics.Sufficiency.Basic
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Statistics.Sufficiency.Factorization

/-!
# Sufficiency in exponential families

The Neyman–Fisher factorization criterion applies to any parametrization of an exponential
family because its density depends on the observation only through the canonical statistic.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti

variable {Θ X E : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The canonical statistic is sufficient for any family of probability measures obtained
by exponential tilting along that statistic. -/
theorem isSufficientStatistic_exponentialFamilyMeasure [Nonempty Θ] {P : Θ → Measure X}
    [∀ θ, IsProbabilityMeasure (P θ)] (μ : Measure X) {T : X → E}
    (hT : Measurable T) (η : Θ → E) (hP : ∀ θ, P θ = exponentialFamilyMeasure μ T (η θ)) :
    IsSufficientStatistic P T := by
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have : SigmaFinite μ := by
    apply Measure.sigmaFinite_of_integrable_exp (f := fun x ↦ ⟪η θ₀, T x⟫)
    by_contra h
    apply NeZero.ne (P θ₀)
    rw [hP, exponentialFamilyMeasure_def, tilted_of_not_integrable h]
  let Z (θ : Θ) := ∫ x, Real.exp ⟪η θ, T x⟫ ∂μ
  let g (θ : Θ) (t : E) := Real.exp ⟪η θ, t⟫ / Z θ
  have hg (θ : Θ) : Measurable (g θ) ∧ ∀ t, 0 ≤ g θ t := by
    have hZ : 0 ≤ Z θ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    exact ⟨by unfold g; fun_prop, fun _ ↦ div_nonneg (Real.exp_pos _).le hZ⟩
  refine isSufficientStatistic_of_exists_factorization P μ (fun θ ↦ g θ ∘ T)
    ?_ T hT g (fun _ ↦ 1) hg measurable_const (by simp)
  intro θ
  refine hasDensity_def.mpr ⟨(hg θ).1.comp hT, Filter.Eventually.of_forall fun x ↦
    (hg θ).2 (T x), ?_⟩
  ext s hs
  rw [hP, exponentialFamilyMeasure_def, tilted_apply' _ _ hs, withDensity_apply _ hs]
  simp only [Function.comp_def, g, Z]

end TauCeti
