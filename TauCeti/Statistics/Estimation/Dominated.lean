/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.Completeness.Dominated
public import TauCeti.Statistics.Estimation.Symmetric
public import TauCeti.Statistics.Samples.EmpiricalMean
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

open MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] {f : X → ℝ}

/-- For a nonempty i.i.d. sample, the empirical mean of `f` is UMVU for its expectation over
all laws dominated by `μ` with finite second moment of `f`. -/
theorem isMinimumVarianceUnbiasedEstimator_empiricalMean_dominatedLpLaws
    (μ : Measure X) (hf : Measurable f) (n : ℕ) [NeZero n] :
    IsMinimumVarianceUnbiasedEstimator
      (fun P : μ.dominatedLpLaws f 2 ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X))
      (empiricalMean f) (fun P ↦ ∫ x, f x ∂(P.val : Measure X)) := by
  have h2 (P : μ.dominatedLpLaws f 2) := (mem_dominatedLpLaws_iff.mp P.property).2
  refine isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex
    (μ.isCompleteStatistic_dominatedLpLaws f 2) ?_ ?_ ?_ ?_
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

end MeasureTheory.Measure
