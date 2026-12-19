/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.Statistics.Estimation.Symmetric
public import TauCeti.Statistics.Samples.EmpiricalMean
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Optimal unbiased estimation of a mean under domination

Fix a reference measure and a real observable. Consider all laws absolutely continuous with
respect to that measure under which the observable has finite second moment. Conditioning on
events of positive probability preserves this class. Hence a function of mean zero throughout
the model has integral zero on every measurable set under each law, so the identity statistic
is complete.

Closure under binary mixtures then makes the empirical mean uniformly minimum variance
unbiased by the symmetric estimator theorem (Pfanzagl, *Parametric Statistical Theory*,
Theorem 3.2.7). Taking the observable to be the identity on the real line and the reference
measure to be Lebesgue measure gives the sample mean for all densities with finite second moment.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {p : ℝ≥0∞}
  {P Q : ProbabilityMeasure X}

/-- Probability laws dominated by `μ` under which `f` belongs to `Lᵖ`. -/
def dominatedLpLaws (μ : Measure X) (f : X → ℝ) (p : ℝ≥0∞) : Set (ProbabilityMeasure X) :=
  {P | (P : Measure X) ≪ μ ∧ MemLp f p (P : Measure X)}

/-- Membership in the dominated model with an `Lᵖ` constraint. -/
@[simp]
theorem mem_dominatedLpLaws_iff :
    P ∈ dominatedLpLaws μ f p ↔ (P : Measure X) ≪ μ ∧ MemLp f p (P : Measure X) :=
  (Iff.rfl)

/-- Conditioning a law in the model on an event of positive probability preserves membership. -/
theorem cond_mem_dominatedLpLaws (hP : P ∈ dominatedLpLaws μ f p) {s : Set X}
    (hs : (P : Measure X) s ≠ 0) :
    (⟨cond (P : Measure X) s, cond_isProbabilityMeasure hs⟩ : ProbabilityMeasure X) ∈
      dominatedLpLaws μ f p := by
  obtain ⟨hac, hp⟩ := mem_dominatedLpLaws_iff.mp hP
  exact mem_dominatedLpLaws_iff.mpr ⟨cond_absolutelyContinuous.trans hac,
    (hp.restrict s).smul_measure (ENNReal.inv_ne_top.mpr hs)⟩

/-- The dominated model with an `Lᵖ` constraint is closed under binary mixtures. -/
theorem convexComb_mem_dominatedLpLaws (hP : P ∈ dominatedLpLaws μ f p)
    (hQ : Q ∈ dominatedLpLaws μ f p) {a b : ℝ≥0∞} (hab : a + b = 1) :
    ProbabilityMeasure.convexComb hab P Q ∈ dominatedLpLaws μ f p := by
  obtain ⟨hac, hp⟩ := mem_dominatedLpLaws_iff.mp hP
  obtain ⟨hbc, hq⟩ := mem_dominatedLpLaws_iff.mp hQ
  rw [mem_dominatedLpLaws_iff, ProbabilityMeasure.toMeasure_convexComb]
  have hfin : a + b ≠ ∞ := by simp [hab]
  exact ⟨(hac.smul_left a).add_left (hbc.smul_left b),
    (hp.smul_measure (ENNReal.add_ne_top.mp hfin).1).add_measure
      (hq.smul_measure (ENNReal.add_ne_top.mp hfin).2)⟩

/-- The identity statistic is complete for all dominated laws satisfying the moment constraint. -/
theorem isCompleteStatistic_dominatedLpLaws (μ : Measure X) (f : X → ℝ) (p : ℝ≥0∞) :
    IsCompleteStatistic (fun P : dominatedLpLaws μ f p ↦ (P.val : Measure X)) id := by
  rw [isCompleteStatistic_iff]
  intro g _ hg P
  simp only [Function.comp_id, id_eq] at hg ⊢
  refine (hg P).1.ae_eq_zero_of_forall_setIntegral_eq_zero fun s _ _ ↦ ?_
  by_cases hs : (P.val : Measure X) s = 0
  · exact setIntegral_measure_zero g hs
  have h := (hg ⟨_, cond_mem_dominatedLpLaws P.property hs⟩).2
  simp only [ProbabilityMeasure.coe_mk, ProbabilityTheory.cond, integral_smul_measure,
    smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (ENNReal.toReal_ne_zero.mpr ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top _ _),
      ENNReal.inv_ne_top.mpr hs⟩)

/-- For a nonempty i.i.d. sample, the empirical mean of `f` is UMVU for its expectation over
all laws dominated by `μ` with finite second moment of `f`. -/
theorem isMinimumVarianceUnbiasedEstimator_empiricalMean (μ : Measure X) (hf : Measurable f)
    (n : ℕ) [NeZero n] :
    IsMinimumVarianceUnbiasedEstimator
      (fun P : dominatedLpLaws μ f 2 ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X))
      (empiricalMean f) (fun P ↦ ∫ x, f x ∂(P.val : Measure X)) := by
  have h2 (P : dominatedLpLaws μ f 2) := (mem_dominatedLpLaws_iff.mp P.property).2
  refine isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex
    (isCompleteStatistic_dominatedLpLaws μ f 2) ?_ ?_ ?_ ?_
  · intro P hP Q hQ a ha
    have hab : (a : ℝ≥0∞) + ((1 - a : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le ha, ENNReal.coe_one]
    exact ⟨_, convexComb_mem_dominatedLpLaws hP hQ hab,
      ProbabilityMeasure.toMeasure_convexComb hab P Q⟩
  · exact IsUnbiasedEstimator.mk (measurable_empiricalMean hf)
      (fun P ↦ integrable_empiricalMean _ ((h2 P).integrable one_le_two))
      (fun P ↦ integral_empiricalMean _ ((h2 P).integrable one_le_two))
  · intro P
    rw [funext (empiricalMean_eq_finiteMean (n := n) f)]
    exact (h2 P).finiteMean_pi
  · intro σ x
    rw [empiricalMean_eq_finiteMean, empiricalMean_eq_finiteMean]
    exact finiteMean_comp_equiv (R := ℝ) (f ∘ x) σ

end TauCeti
