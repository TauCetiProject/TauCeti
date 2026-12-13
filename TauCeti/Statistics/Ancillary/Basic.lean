/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ancillary statistics

A statistic `T : X → S` is **ancillary** for a family of laws `P : Θ → Measure X` when it is
measurable and its law `(P θ).map T` does not depend on the parameter `θ`: on its own, `T` carries
no information about `θ`. Basu's theorem states that a boundedly complete sufficient statistic is
independent of every ancillary statistic.

## Main definitions

* `TauCeti.IsAncillaryStatistic P T`: the statistic `T` is ancillary for the family `P`.

## Main results

* `TauCeti.IsAncillaryStatistic.map_eq`, `TauCeti.IsAncillaryStatistic.integral_comp_eq`: the
  law of an ancillary statistic, and hence every mean of a function of it, is the same under all
  laws of the family.
* `TauCeti.IsAncillaryStatistic.comp`: a measurable function of an ancillary statistic is
  ancillary.
* `TauCeti.isAncillaryStatistic_const_iff`, `TauCeti.isAncillaryStatistic_const`: a constant
  statistic is ancillary exactly when all laws of the family have the same total mass, for
  instance for a family of probability measures.
* `TauCeti.isAncillaryStatistic_of_forall_eq`: for a family consisting of a single law, every
  measurable statistic is ancillary.

The definition is that of `CKSD.IsAncillaryStatistic` in `CKSD/Inference/Model.lean` of
lean-CKSD.

## References

* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter (1994), Definition 1.8.1, p. 44.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {Θ X S S' E : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace S']
  {P : Θ → Measure X} {T : X → S}

/-- The statistic `T : X → S` is **ancillary** for the family of laws `P : Θ → Measure X`: it is
measurable and its law `(P θ).map T` is the same for every parameter `θ`. -/
def IsAncillaryStatistic (P : Θ → Measure X) (T : X → S) : Prop :=
  Measurable T ∧ ∀ θ θ', (P θ).map T = (P θ').map T

/-- Unfolding `TauCeti.IsAncillaryStatistic`. -/
theorem isAncillaryStatistic_iff :
    IsAncillaryStatistic P T ↔ Measurable T ∧ ∀ θ θ', (P θ).map T = (P θ').map T :=
  Iff.rfl

/-- An ancillary statistic is measurable. -/
@[fun_prop]
theorem IsAncillaryStatistic.measurable (h : IsAncillaryStatistic P T) : Measurable T :=
  h.1

/-- The law of an ancillary statistic does not depend on the parameter. -/
theorem IsAncillaryStatistic.map_eq (h : IsAncillaryStatistic P T) (θ θ' : Θ) :
    (P θ).map T = (P θ').map T :=
  h.2 θ θ'

/-- The mean of a function of an ancillary statistic does not depend on the parameter. -/
theorem IsAncillaryStatistic.integral_comp_eq [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsAncillaryStatistic P T) {g : S → E} {θ : Θ}
    (hg : AEStronglyMeasurable g ((P θ).map T)) (θ' : Θ) :
    ∫ x, g (T x) ∂P θ = ∫ x, g (T x) ∂P θ' := by
  have hg' : AEStronglyMeasurable g ((P θ').map T) := h.map_eq θ θ' ▸ hg
  rw [← integral_map h.measurable.aemeasurable hg, ← integral_map h.measurable.aemeasurable hg',
    h.map_eq θ θ']

/-- A measurable function of an ancillary statistic is ancillary. -/
theorem IsAncillaryStatistic.comp (h : IsAncillaryStatistic P T) {φ : S → S'}
    (hφ : Measurable φ) : IsAncillaryStatistic P (φ ∘ T) :=
  ⟨hφ.comp h.measurable, fun θ θ' ↦ by
    rw [← Measure.map_map hφ h.measurable, ← Measure.map_map hφ h.measurable, h.map_eq θ θ']⟩

/-- A constant statistic is ancillary for a family of measures if and only if all measures of
the family have the same total mass. -/
theorem isAncillaryStatistic_const_iff (s₀ : S) :
    IsAncillaryStatistic P (fun _ ↦ s₀) ↔ ∀ θ θ', P θ univ = P θ' univ := by
  simp only [isAncillaryStatistic_iff, measurable_const, true_and, Measure.map_const]
  refine forall₂_congr fun θ θ' ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using congrArg (· univ) h

/-- A constant statistic is ancillary for every family of probability measures. -/
theorem isAncillaryStatistic_const [∀ θ, IsProbabilityMeasure (P θ)] (s₀ : S) :
    IsAncillaryStatistic P (fun _ ↦ s₀) :=
  (isAncillaryStatistic_const_iff s₀).mpr fun _ _ ↦ by simp

/-- For a family consisting of a single law, every measurable statistic is ancillary. -/
theorem isAncillaryStatistic_of_forall_eq (hP : ∀ θ θ', P θ = P θ') (hT : Measurable T) :
    IsAncillaryStatistic P T :=
  ⟨hT, fun θ θ' ↦ by rw [hP θ θ']⟩

end TauCeti
