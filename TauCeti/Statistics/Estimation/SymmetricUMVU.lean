/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Completeness.Symmetric
public import TauCeti.Statistics.Samples.UStatistic

import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Symmetric unbiased estimators are UMVU in a convex complete model

Let `C` be a set of probability laws on `X` that is closed under binary mixtures and for which the
identity statistic is complete, and consider the `n`-sample model `{Pⁿ | P ∈ C}`. A
square-integrable unbiased estimator that does not depend on the order of the observations has
uniformly minimum variance among the square-integrable unbiased estimators of the same quantity.
In particular a square-integrable U-statistic with a `Pᵐ`-integrable kernel `h`, `m ≤ n`, is a UMVU
estimator of `P ↦ ∫ h d(Pᵐ)`.

The proof uses the covariance criterion. If `U` is an unbiased estimator of zero, its average over
the permutations of the sample, which is the U-statistic `uStatistic n n U`, is symmetric with
mean zero under every `Pⁿ`, hence vanishes almost everywhere by the completeness of symmetric
statistics. For a symmetric `W` the integral of `W * U` equals that of `W * uStatistic n n U`,
since the law `Pⁿ` is invariant under permutations, so `W` and `U` are uncorrelated.

## Main results

* `TauCeti.ae_eq_zero_uStatistic_of_isCompleteStatistic_of_convex`: the average over the
  permutations of the sample of an unbiased estimator of zero vanishes almost everywhere.
* `TauCeti.covariance_eq_zero_pi_of_isCompleteStatistic_of_convex`: a symmetric function of the
  sample is uncorrelated with every unbiased estimator of zero.
* `TauCeti.isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex`: a symmetric
  square-integrable unbiased estimator is UMVU.
* `TauCeti.isMinimumVarianceUnbiasedEstimator_uStatistic`: a square-integrable U-statistic is
  UMVU for the mean of its kernel.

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
    uStatistic n n U =ᵐ[Measure.pi fun _ : Fin n ↦ (P : Measure X)] 0 :=
  ae_eq_zero_pi_of_isCompleteStatistic_of_convex hc hconv (measurable_uStatistic hU.measurable)
    (fun σ x ↦ uStatistic_comp_perm U x σ)
    (fun Q hQ ↦ ⟨integrable_uStatistic (Q : Measure X) (hU.integrable ⟨Q, hQ⟩),
      (integral_uStatistic (Q : Measure X) le_rfl (hU.integrable ⟨Q, hQ⟩)).trans
        (hU.integral_eq ⟨Q, hQ⟩)⟩) hP

/-- Let `C` be a set of probability laws that is closed under binary mixtures and for which the
identity statistic is complete. In the `n`-sample model `{Pⁿ | P ∈ C}`, a function `W` of the
sample that is invariant under every permutation of the observations has covariance zero with
every unbiased estimator `U` of zero, under every `Pⁿ`. No integrability of `W` is assumed: if
`W * U` is not integrable, the covariance is zero by convention. -/
theorem covariance_eq_zero_pi_of_isCompleteStatistic_of_convex
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {W U : (Fin n → X) → ℝ} (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, W (x ∘ σ) = W x)
    (hU : IsUnbiasedEstimator (fun P : C ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X)) U
      fun _ ↦ 0)
    {P : ProbabilityMeasure X} (hP : P ∈ C) :
    cov[W, U; Measure.pi fun _ : Fin n ↦ (P : Measure X)] = 0 := by
  set μ := Measure.pi fun _ : Fin n ↦ (P : Measure X)
  have hU1 : Integrable U μ := hU.integrable ⟨P, hP⟩
  have hU0 : ∫ x, U x ∂μ = 0 := hU.integral_eq ⟨P, hP⟩
  rw [covariance, hU0]
  simp only [sub_zero]
  by_cases hWU : Integrable (fun x ↦ W x * U x) μ
  swap
  · -- If `W * U` is not integrable, neither is `(W - c) * U`, and the integral is `0`.
    refine integral_undef fun hi ↦ hWU ?_
    exact (hi.add (hU1.const_mul (∫ x, W x ∂μ))).congr
      (.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)
  -- Each selection of the sample by a self-embedding of `Fin n` preserves `μ` and `W`.
  have key (f : Fin n ↪ Fin n) : Integrable (fun x ↦ W x * U (x ∘ f)) μ ∧
      ∫ x, W x * U (x ∘ f) ∂μ = ∫ x, W x * U x ∂μ := by
    have hmp := measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ (P : Measure X)) f
    have hf : ⇑f.equivOfFiniteSelfEmbedding = ⇑f :=
      congrArg DFunLike.coe f.toEmbedding_equivOfFiniteSelfEmbedding
    have hW (x : Fin n → X) : W (fun i ↦ x (f i)) = W x :=
      hf ▸ hsym f.equivOfFiniteSelfEmbedding x
    refine ⟨(hmp.integrable_comp_of_integrable hWU).congr (.of_forall fun x ↦ ?_), ?_⟩
    · simp only [Function.comp_def, hW]
    · rw [← hmp.hasLaw.integral_comp hWU.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun x ↦ by simp only [Function.comp_def, hW])
  have hV := ae_eq_zero_uStatistic_of_isCompleteStatistic_of_convex hc hconv hU hP
  have : Nonempty (Fin n ↪ Fin n) := ⟨.refl _⟩
  calc ∫ x, (W x - ∫ y, W y ∂μ) * U x ∂μ
      = ∫ x, W x * U x ∂μ - (∫ y, W y ∂μ) * ∫ x, U x ∂μ := by
        simp_rw [sub_mul]
        rw [integral_sub hWU (hU1.const_mul _), integral_const_mul]
    _ = 𝔼 f : Fin n ↪ Fin n, ∫ x, W x * U (x ∘ f) ∂μ := by
        simp only [hU0, mul_zero, sub_zero, (key _).2, Fintype.expect_const]
    _ = ∫ x, W x * uStatistic n n U x ∂μ := by
        rw [← integral_expect fun f _ ↦ (key f).1]
        simp_rw [uStatistic_eq_expect, Finset.mul_expect]
    _ = 0 := integral_eq_zero_of_ae (hV.mono fun x hx ↦ by simp [hx])

/-- **Symmetric unbiased estimators are UMVU.** Let `C` be a set of probability laws on `X` that
is closed under binary mixtures and for which the identity statistic is complete. In the
`n`-sample model `{Pⁿ | P ∈ C}`, an unbiased estimator `W` of `g` that is invariant under every
permutation of the observations and square-integrable under every `Pⁿ` has uniformly minimum
variance among the square-integrable unbiased estimators of `g`. -/
theorem isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {W : (Fin n → X) → ℝ} {g : C → ℝ} (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, W (x ∘ σ) = W x)
    (hW : IsUnbiasedEstimator (fun P : C ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X)) W g)
    (hW2 : ∀ P : C, MemLp W 2 (Measure.pi fun _ : Fin n ↦ (P.val : Measure X))) :
    IsMinimumVarianceUnbiasedEstimator
      (fun P : C ↦ Measure.pi fun _ : Fin n ↦ (P.val : Measure X)) W g :=
  (isMinimumVarianceUnbiasedEstimator_iff_covariance_eq_zero _ W g hW hW2).2 fun _ hU _ P ↦
    covariance_eq_zero_pi_of_isCompleteStatistic_of_convex hc hconv hsym hU P.property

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
    (fun σ x ↦ uStatistic_comp_perm h x σ)
    (isUnbiasedEstimator_uStatistic (fun P : C ↦ (P.val : Measure X)) hmn hh
      fun P ↦ hint P P.property)
    fun P ↦ h2 P P.property

end TauCeti
