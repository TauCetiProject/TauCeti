/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.Statistics.Completeness.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Probability.ConditionalProbability

/-!
# Completeness of dominated laws with a moment constraint

Conditioning on events of positive probability preserves absolute continuity and membership
of a fixed observable in `Lᵖ`. Hence a function of mean zero throughout the model has integral
zero on every measurable set under each law, so the identity statistic is complete.
The model is also closed under binary mixtures.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

namespace TauCeti

/-- The identity statistic is complete for any model closed under conditioning on
measurable events of positive probability. -/
theorem isCompleteStatistic_of_cond_mem {X : Type*} [MeasurableSpace X]
    {C : Set (ProbabilityMeasure X)}
    (hC : ∀ P ∈ C, ∀ s, MeasurableSet s → ∀ hs : (P : Measure X) s ≠ 0,
      (⟨cond (P : Measure X) s, cond_isProbabilityMeasure hs⟩ : ProbabilityMeasure X) ∈ C) :
    IsCompleteStatistic (fun P : C ↦ (P.val : Measure X)) id := by
  rw [isCompleteStatistic_iff]
  intro g _ hg P
  simp only [Function.comp_id, id_eq] at hg ⊢
  refine (hg P).1.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hsm _ ↦ ?_
  by_cases hs : (P.val : Measure X) s = 0
  · exact setIntegral_measure_zero g hs
  have h := (hg ⟨_, hC _ P.property s hsm hs⟩).2
  simp only [ProbabilityMeasure.coe_mk] at h
  rw [← Measure.toNNReal_smul_integral_cond_eq_setIntegral _ _ _ (measure_ne_top _ _), h, smul_zero]

end TauCeti

namespace MeasureTheory.Measure

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {f : X → E} {p : ℝ≥0∞} {P Q : ProbabilityMeasure X}

/-- Probability laws dominated by `μ` under which `f` belongs to `Lᵖ`. -/
def dominatedLpLaws (μ : Measure X) (f : X → E) (p : ℝ≥0∞) : Set (ProbabilityMeasure X) :=
  {P | (P : Measure X) ≪ μ ∧ MemLp f p (P : Measure X)}

/-- Membership in the dominated model with an `Lᵖ` constraint. -/
@[simp]
theorem mem_dominatedLpLaws_iff :
    P ∈ μ.dominatedLpLaws f p ↔ (P : Measure X) ≪ μ ∧ MemLp f p (P : Measure X) :=
  (Iff.rfl)

/-- Conditioning a law in the model on an event of positive probability preserves membership. -/
theorem cond_mem_dominatedLpLaws (hP : P ∈ μ.dominatedLpLaws f p) {s : Set X}
    (hs : (P : Measure X) s ≠ 0) :
    (⟨cond (P : Measure X) s, cond_isProbabilityMeasure hs⟩ : ProbabilityMeasure X) ∈
      μ.dominatedLpLaws f p := by
  obtain ⟨hac, hp⟩ := mem_dominatedLpLaws_iff.mp hP
  apply mem_dominatedLpLaws_iff.mpr
  rw [ProbabilityMeasure.coe_mk]
  refine ⟨cond_absolutelyContinuous.trans hac, ?_⟩
  rw [ProbabilityTheory.cond]
  exact (hp.restrict s).smul_measure (ENNReal.inv_ne_top.mpr hs)

/-- The dominated model with an `Lᵖ` constraint is closed under binary mixtures. -/
theorem convexComb_mem_dominatedLpLaws (hP : P ∈ μ.dominatedLpLaws f p)
    (hQ : Q ∈ μ.dominatedLpLaws f p) {a b : ℝ≥0∞} (hab : a + b = 1) :
    ProbabilityMeasure.convexComb hab P Q ∈ μ.dominatedLpLaws f p := by
  obtain ⟨hac, hp⟩ := mem_dominatedLpLaws_iff.mp hP
  obtain ⟨hbc, hq⟩ := mem_dominatedLpLaws_iff.mp hQ
  rw [mem_dominatedLpLaws_iff, ProbabilityMeasure.toMeasure_convexComb]
  have hfin : a + b ≠ ∞ := by simp [hab]
  exact ⟨(hac.smul_left a).add_left (hbc.smul_left b),
    (hp.smul_measure (ENNReal.add_ne_top.mp hfin).1).add_measure
      (hq.smul_measure (ENNReal.add_ne_top.mp hfin).2)⟩

/-- The identity statistic is complete for all dominated laws satisfying the moment constraint. -/
theorem isCompleteStatistic_dominatedLpLaws (μ : Measure X) (f : X → E) (p : ℝ≥0∞) :
    IsCompleteStatistic (fun P : μ.dominatedLpLaws f p ↦ (P.val : Measure X)) id :=
  isCompleteStatistic_of_cond_mem fun _ hP _ _ hs ↦ cond_mem_dominatedLpLaws hP hs

end MeasureTheory.Measure
