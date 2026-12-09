/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Completeness.Symmetric
public import TauCeti.Statistics.Samples.UStatistic

import TauCeti.Probability.Moments.Covariance

/-!
# Symmetric unbiased estimators are UMVU in a convex complete model

Let `C` be a set of probability laws on `X` that is closed under binary mixtures and for which the
identity statistic is complete, and consider the `n`-sample model `{Pⁿ | P ∈ C}`. A
square-integrable unbiased estimator invariant almost everywhere under each permutation has
uniformly minimum variance among the square-integrable unbiased estimators of the same quantity.
In particular, for a measurable kernel `h` of `m ≤ n` arguments that is `Pᵐ`-integrable for
every `P ∈ C`, a U-statistic square-integrable under every `Pⁿ` is a UMVU estimator of
`P ↦ ∫ h d(Pᵐ)`.

The proof uses the covariance criterion. If `U` is an unbiased estimator of zero, its average over
the permutations of the sample, which is the U-statistic `uStatistic n n U`, is symmetric with
mean zero under every `Pⁿ`, hence vanishes almost everywhere by the completeness of symmetric
statistics. For an almost-everywhere symmetric `W` with integrable `W * U`, the integral of
`W * U` equals that of `W * uStatistic n n U`, since `Pⁿ` is invariant under permutations. Thus
Mathlib's covariance evaluates to zero; for a nonintegrable product the same conclusion follows
from the convention that its integral, and that of the centered product, is zero.

## Main results

* `TauCeti.ae_eq_zero_uStatistic_of_isCompleteStatistic_of_convex`: the average over the
  permutations of the sample of an unbiased estimator of zero vanishes almost everywhere.
* `TauCeti.covariance_eq_zero_pi_of_isCompleteStatistic_of_convex`: Mathlib's covariance of an
  almost-everywhere symmetric function with every unbiased estimator of zero evaluates to zero.
* `TauCeti.isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex`: an a.e.
  symmetric square-integrable unbiased estimator is UMVU.
* `TauCeti.isMinimumVarianceUnbiasedEstimator_uStatistic`: for a measurable kernel of `m ≤ n`
  arguments, integrable under every `Pᵐ`, the U-statistic is UMVU for its kernel mean when it is
  square-integrable under every `Pⁿ`.

## References

* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter (1994), Theorem 3.2.7, p. 108.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {C : Set (ProbabilityMeasure X)} {n : ℕ}

/-- Let `C` be a set of probability laws that is closed under binary mixtures and for which the
identity statistic is complete. If `U` is an unbiased estimator of zero in the `n`-sample model
`{Pⁿ | P ∈ C}`, then its average over the permutations of the sample, the U-statistic
`uStatistic n n U`, vanishes `Pⁿ`-almost everywhere for every `P ∈ C`. -/
theorem ae_eq_zero_uStatistic_of_isCompleteStatistic_of_convex
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {U : (Fin n → X) → ℝ}
    (hU : IsUnbiasedEstimator (fun P : C ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X)) U
      fun _ ↦ 0)
    {P : ProbabilityMeasure X} (hP : P ∈ C) :
    uStatistic n n U =ᵐ[Measure.pi fun _ : Fin n ↦ (P : Measure X)] 0 := by
  have hV := isUnbiasedEstimator_uStatistic (fun Q : C ↦ (Q.val : Measure X))
    le_rfl hU.measurable hU.integrable
  exact ae_eq_zero_pi_of_isCompleteStatistic_of_convex hc hconv hV.measurable
    (fun σ x ↦ uStatistic_comp_perm U x σ)
    (fun Q hQ ↦ ⟨hV.integrable ⟨Q, hQ⟩,
      (hV.integral_eq ⟨Q, hQ⟩).trans (hU.integral_eq ⟨Q, hQ⟩)⟩) hP

/-- Let `C` be a set of probability laws that is closed under binary mixtures and for which the
identity statistic is complete. In the `n`-sample model `{Pⁿ | P ∈ C}`, a function `W` of the
sample that is invariant almost everywhere under each permutation has covariance zero with
every unbiased estimator `U` of zero, under every `Pⁿ`. No integrability of `W` is assumed: if
`W * U` is not integrable, the covariance is zero by convention. -/
theorem covariance_eq_zero_pi_of_isCompleteStatistic_of_convex
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {W U : (Fin n → X) → ℝ}
    (hU : IsUnbiasedEstimator (fun P : C ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X)) U
      fun _ ↦ 0)
    {P : ProbabilityMeasure X} (hP : P ∈ C)
    (hsym : ∀ σ : Equiv.Perm (Fin n),
      (fun x ↦ W (x ∘ σ)) =ᵐ[Measure.pi fun _ : Fin n ↦ (P : Measure X)] W) :
    cov[W, U; Measure.pi fun _ : Fin n ↦ (P : Measure X)] = 0 := by
  rw [covariance_eq_integral_mul_of_integral_eq_zero (hU.integrable ⟨P, hP⟩)
    (hU.integral_eq ⟨P, hP⟩)]
  by_cases hWU : Integrable (fun x ↦ W x * U x) (Measure.pi fun _ : Fin n ↦ (P : Measure X))
  · rw [← integral_mul_uStatistic (P : Measure X) hsym hWU]
    exact integral_eq_zero_of_ae
      ((ae_eq_zero_uStatistic_of_isCompleteStatistic_of_convex hc hconv hU hP).mono
        fun x hx ↦ by simp [hx])
  · exact integral_undef hWU

/-- **Symmetric unbiased estimators are UMVU.** Let `C` be a set of probability laws on `X` that
is closed under binary mixtures and for which the identity statistic is complete. In the
`n`-sample model `{Pⁿ | P ∈ C}`, an unbiased estimator `W` of `g` that is invariant under every
permutation of the observations almost everywhere under each sample law, and square-integrable
under every `Pⁿ`, has uniformly minimum variance among the square-integrable unbiased estimators
of `g`. -/
theorem isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {W : (Fin n → X) → ℝ} {g : C → ℝ}
    (hsym : ∀ P : C, ∀ σ : Equiv.Perm (Fin n),
      (fun x ↦ W (x ∘ σ)) =ᵐ[Measure.pi fun _ : Fin n ↦ (P.val : Measure X)] W)
    (hW : IsUnbiasedEstimator (fun P : C ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X)) W g)
    (hW2 : ∀ P : C, MemLp W 2 (Measure.pi fun _ : Fin n ↦ (P.val : Measure X))) :
    IsMinimumVarianceUnbiasedEstimator
      (fun P : C ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X)) W g :=
  (isMinimumVarianceUnbiasedEstimator_iff_covariance_eq_zero _ W g hW hW2).2 fun _ hU _ P ↦
    covariance_eq_zero_pi_of_isCompleteStatistic_of_convex hc hconv hU P.property (hsym P)

/-- **U-statistics are UMVU.** Let `C` be a set of probability laws on `X` that is closed under
binary mixtures and for which the identity statistic is complete, and let `h` be a measurable
kernel of `m ≤ n` arguments that is `Pᵐ`-integrable for every `P ∈ C`. If the U-statistic
`uStatistic m n h` is square-integrable under every `Pⁿ`, `P ∈ C`, then it is a uniformly minimum
variance unbiased estimator of `P ↦ ∫ h d(Pᵐ)` in the `n`-sample model `{Pⁿ | P ∈ C}`. -/
theorem isMinimumVarianceUnbiasedEstimator_uStatistic
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {m : ℕ} (hmn : m ≤ n) (h : (Fin m → X) → ℝ) (hh : Measurable h)
    (hint : ∀ P ∈ C, Integrable h (Measure.pi fun _ : Fin m ↦ (P : Measure X)))
    (h2 : ∀ P ∈ C, MemLp (uStatistic m n h) 2 (Measure.pi fun _ : Fin n ↦ (P : Measure X))) :
    IsMinimumVarianceUnbiasedEstimator
      (fun P : C ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X)) (uStatistic m n h)
      (fun P ↦ ∫ x, h x ∂(Measure.pi fun _ : Fin m ↦ (P.val : Measure X))) :=
  isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex hc hconv
    (fun _ σ ↦ .of_forall fun x ↦ uStatistic_comp_perm h x σ)
    (isUnbiasedEstimator_uStatistic (fun P : C ↦ (P.val : Measure X)) hmn hh
      fun P ↦ hint P P.property)
    fun P ↦ h2 P P.property

end TauCeti
