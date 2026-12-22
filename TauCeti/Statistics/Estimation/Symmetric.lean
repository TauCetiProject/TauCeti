/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Statistics.Completeness.Symmetric
public import TauCeti.Statistics.Samples.EmpiricalMean
public import TauCeti.Statistics.Samples.UStatistic
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Symmetric UMVU estimators and U-statistics

Let `C` be a set of probability laws on `X` that is closed under binary mixtures and for which the
identity statistic is complete, and consider the nonparametric `n`-sample model
`{Pⁿ | P ∈ C}`. In this model every square-integrable unbiased estimator that is a symmetric
function of the observations is a uniformly minimum variance unbiased (UMVU) estimator. In
particular, a square-integrable U-statistic `uStatistic m n h` with `m ≤ n` is the UMVU estimator
of `P ↦ ∫ h dPᵐ`. For instance, for real observations the U-statistic with kernel `x₁` (the sample
mean) is the UMVU estimator of the mean in such a model whose laws have finite second moments, and
the U-statistic with kernel `(x₁ - x₂)² / 2` (which is the sample variance with divisor `n - 1`)
is the UMVU estimator of the variance in such a model whose laws have finite fourth moments; these
moment conditions are what make the estimators square-integrable under every `Pⁿ`. This file
does not prove these identifications of the U-statistics with the sample mean and variance; it
proves directly that the empirical mean of a square-integrable real observable is UMVU.

## Main results

* `TauCeti.integral_mul_eq_zero_of_isCompleteStatistic_of_convex`: a symmetric function of the
  observations is orthogonal in `L²(Pⁿ)` to every function of mean `0` under all `Pⁿ`, `P ∈ C`.
* `TauCeti.isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex`: a symmetric
  square-integrable unbiased estimator is UMVU.
* `TauCeti.isMinimumVarianceUnbiasedEstimator_uStatistic`: a square-integrable U-statistic is the
  UMVU estimator of `P ↦ ∫ h dPᵐ`.
* `TauCeti.isMinimumVarianceUnbiasedEstimator_empiricalMean`: for a nonempty sample and a
  measurable real observable with finite second moment under every `P ∈ C`, the empirical mean is
  the UMVU estimator of `P ↦ ∫ x, f x ∂P`.

## Implementation notes

The UMVU property is proved through the covariance characterization
`TauCeti.isMinimumVarianceUnbiasedEstimator_iff_covariance_eq_zero`. Let `W` be symmetric and let
`U` be a square-integrable unbiased estimator of `0`. Since `Pⁿ` is invariant under permuting the
observations and `W` is symmetric, `∫ W · (U ∘ σ) dPⁿ = ∫ W · U dPⁿ` for every permutation `σ`, so
`∫ W · U dPⁿ` equals `∫ W · Ū dPⁿ` for the average `Ū` of the `U ∘ σ` over all permutations. The
average `Ū` is symmetric with mean `0` under every `Pⁿ`, so it vanishes `Pⁿ`-almost everywhere by
the completeness of symmetric statistics, `TauCeti.ae_eq_zero_pi_of_isCompleteStatistic_of_convex`.
Hence `W` and `U` are uncorrelated.

## References

* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter (1994), Theorem 3.2.7.
-/

public section

open MeasureTheory ProbabilityTheory

open scoped BigOperators ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {C : Set (ProbabilityMeasure X)} {n : ℕ}

/-- **Orthogonality to estimators of zero.** Let `C` be a set of probability laws on `X` that is
closed under binary mixtures and for which the identity statistic is complete. Let `W` be a
symmetric function of `n` observations and `U` a measurable function that is integrable with
mean `0` under every `Qⁿ`, `Q ∈ C`. Then `∫ W · U dPⁿ = 0` for every `P ∈ C` under which `W · U`
is integrable, for instance when `W` and `U` are square-integrable. -/
theorem integral_mul_eq_zero_of_isCompleteStatistic_of_convex
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {W U : (Fin n → X) → ℝ} (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, W (x ∘ σ) = W x)
    (hUm : Measurable U) (hU : ∀ P ∈ C, Integrable U (Measure.pi fun _ : Fin n ↦ (P : Measure X)))
    (hU0 : ∀ P ∈ C, ∫ x, U x ∂(Measure.pi fun _ : Fin n ↦ (P : Measure X)) = 0)
    {P : ProbabilityMeasure X} (hP : P ∈ C)
    (hWU : Integrable (fun x ↦ W x * U x) (Measure.pi fun _ : Fin n ↦ (P : Measure X))) :
    ∫ x, W x * U x ∂(Measure.pi fun _ : Fin n ↦ (P : Measure X)) = 0 := by
  -- Permuting the observations of an i.i.d. sample preserves its law.
  have hperm (Q : ProbabilityMeasure X) (σ : Equiv.Perm (Fin n)) :
      MeasurePreserving (fun x : Fin n → X ↦ x ∘ σ) (Measure.pi fun _ ↦ (Q : Measure X))
        (Measure.pi fun _ ↦ (Q : Measure X)) :=
    measurePreserving_pi_comp_embedding (fun _ ↦ (Q : Measure X)) σ.toEmbedding
  -- The symmetrization `Ū` of `U` is a symmetric function of mean `0` under every `Qⁿ`, `Q ∈ C`.
  set Ubar : (Fin n → X) → ℝ := fun x ↦ 𝔼 σ : Equiv.Perm (Fin n), U (x ∘ σ) with hUbar
  have hUσ {Q : ProbabilityMeasure X} (hQ : Q ∈ C) (σ : Equiv.Perm (Fin n)) :
      Integrable (fun x : Fin n → X ↦ U (x ∘ σ)) (Measure.pi fun _ ↦ (Q : Measure X)) :=
    (hperm Q σ).integrable_comp_of_integrable (hU Q hQ)
  have hUbar0 : Ubar =ᵐ[Measure.pi fun _ : Fin n ↦ (P : Measure X)] 0 := by
    refine ae_eq_zero_pi_of_isCompleteStatistic_of_convex hc hconv ?_ (fun τ x ↦ ?_)
      (fun Q hQ ↦ ⟨integrable_expect fun σ _ ↦ hUσ hQ σ, ?_⟩) hP
    · simp only [Finset.expect_eq_sum_div_card]
      exact (Finset.measurable_sum _ fun σ _ ↦ hUm.comp (hperm P σ).measurable).div_const _
    · -- Precomposing with `τ` reindexes the average by `σ ↦ τ * σ`.
      exact Fintype.expect_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by
        rw [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_assoc]
    · rw [integral_expect fun σ _ ↦ hUσ hQ σ]
      refine Finset.expect_eq_zero fun σ _ ↦ ?_
      exact ((hperm Q σ).hasLaw.integral_comp (hU Q hQ).aestronglyMeasurable).trans (hU0 Q hQ)
  -- By symmetry of `W`, replacing `U` by `U ∘ σ` does not change `∫ W · U`, so `∫ W · U = ∫ W · Ū`.
  have hcomp (σ : Equiv.Perm (Fin n)) :
      (fun x ↦ W x * U (x ∘ σ)) = (fun y ↦ W y * U y) ∘ fun x : Fin n → X ↦ x ∘ σ :=
    funext fun x ↦ by simp only [Function.comp_apply, hsym]
  have hWUσ (σ : Equiv.Perm (Fin n)) :
      ∫ x, W x * U (x ∘ σ) ∂(Measure.pi fun _ : Fin n ↦ (P : Measure X)) =
        ∫ x, W x * U x ∂(Measure.pi fun _ : Fin n ↦ (P : Measure X)) := by
    rw [hcomp σ]
    exact (hperm P σ).hasLaw.integral_comp hWU.aestronglyMeasurable
  have hint (σ : Equiv.Perm (Fin n)) :
      Integrable (fun x ↦ W x * U (x ∘ σ)) (Measure.pi fun _ : Fin n ↦ (P : Measure X)) := by
    rw [hcomp σ]
    exact (hperm P σ).integrable_comp_of_integrable hWU
  calc ∫ x, W x * U x ∂(Measure.pi fun _ : Fin n ↦ (P : Measure X))
      = 𝔼 σ : Equiv.Perm (Fin n), ∫ x, W x * U (x ∘ σ) ∂(Measure.pi fun _ ↦ (P : Measure X)) := by
        simp_rw [hWUσ, Finset.expect_const Finset.univ_nonempty]
    _ = ∫ x, W x * Ubar x ∂(Measure.pi fun _ : Fin n ↦ (P : Measure X)) := by
        simp_rw [hUbar, Finset.mul_expect, integral_expect fun σ _ ↦ hint σ]
    _ = 0 := integral_eq_zero_of_ae (hUbar0.mono fun x hx ↦ by simp [hx])

/-- **Symmetric unbiased estimators are UMVU.** Let `C` be a set of probability laws on `X` that
is closed under binary mixtures and for which the identity statistic is complete. In the
`n`-sample model `P ↦ Pⁿ`, `P ∈ C`, every unbiased estimator `W` of `g` that is a symmetric
function of the observations and is square-integrable under every `Pⁿ` is a uniformly minimum
variance unbiased estimator of `g`. -/
theorem isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {W : (Fin n → X) → ℝ} {g : C → ℝ}
    (hW : IsUnbiasedEstimator
      (fun P : C ↦ Measure.pi fun _ : Fin n ↦ ((P : ProbabilityMeasure X) : Measure X)) W g)
    (hW2 : ∀ P : C, MemLp W 2 (Measure.pi fun _ : Fin n ↦ ((P : ProbabilityMeasure X) : Measure X)))
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, W (x ∘ σ) = W x) :
    IsMinimumVarianceUnbiasedEstimator
      (fun P : C ↦ Measure.pi fun _ : Fin n ↦ ((P : ProbabilityMeasure X) : Measure X)) W g := by
  refine (isMinimumVarianceUnbiasedEstimator_iff_covariance_eq_zero _ W g hW hW2).2
    fun U hU hU2 P ↦ ?_
  rw [covariance_eq_sub (hW2 P) (hU2 P), hU.integral_eq P, mul_zero, sub_zero]
  exact integral_mul_eq_zero_of_isCompleteStatistic_of_convex hc hconv hsym hU.measurable
    (fun Q hQ ↦ hU.integrable ⟨Q, hQ⟩) (fun Q hQ ↦ hU.integral_eq ⟨Q, hQ⟩) P.property
    ((hW2 P).integrable_mul (hU2 P))

/-- **U-statistics are UMVU.** Let `C` be a set of probability laws on `X` that is closed under
binary mixtures and for which the identity statistic is complete, and let `h` be a measurable
kernel of `m ≤ n` arguments that is integrable under every `Pᵐ`, `P ∈ C`. If the U-statistic
`uStatistic m n h` is square-integrable under every `Pⁿ`, `P ∈ C`, then it is the uniformly
minimum variance unbiased estimator of `P ↦ ∫ h dPᵐ` in the `n`-sample model `P ↦ Pⁿ`. -/
theorem isMinimumVarianceUnbiasedEstimator_uStatistic
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {m : ℕ} (hmn : m ≤ n) {h : (Fin m → X) → ℝ} (hh : Measurable h)
    (hint : ∀ P ∈ C, Integrable h (Measure.pi fun _ : Fin m ↦ (P : Measure X)))
    (h2 : ∀ P ∈ C, MemLp (uStatistic m n h) 2 (Measure.pi fun _ : Fin n ↦ (P : Measure X))) :
    IsMinimumVarianceUnbiasedEstimator
      (fun P : C ↦ Measure.pi fun _ : Fin n ↦ ((P : ProbabilityMeasure X) : Measure X))
      (uStatistic m n h)
      (fun P : C ↦
        ∫ y, h y ∂(Measure.pi fun _ : Fin m ↦ ((P : ProbabilityMeasure X) : Measure X))) :=
  isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex hc hconv
    (isUnbiasedEstimator_uStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) hmn hh
      fun P ↦ hint P P.property)
    (fun P ↦ h2 P P.property) fun σ x ↦ uStatistic_comp_perm h x σ

/-- **The empirical mean is UMVU.** Let `C` be a set of probability laws on `X` that is closed
under binary mixtures and for which the identity statistic is complete, and let `f : X → ℝ` be
measurable and square-integrable under every `P ∈ C`. Then for a nonempty i.i.d. sample of
size `n`, the empirical mean `empiricalMean f` is the uniformly minimum variance unbiased
estimator of `P ↦ ∫ x, f x ∂P` in the `n`-sample model `P ↦ Pⁿ`. -/
theorem isMinimumVarianceUnbiasedEstimator_empiricalMean [NeZero n]
    (hc : IsCompleteStatistic (fun P : C ↦ ((P : ProbabilityMeasure X) : Measure X)) id)
    (hconv : ∀ P ∈ C, ∀ Q ∈ C, ∀ a : ℝ≥0, a ≤ 1 →
      ∃ R ∈ C, (R : Measure X) = (a : ℝ≥0∞) • (P : Measure X) +
        ((1 - a : ℝ≥0) : ℝ≥0∞) • (Q : Measure X))
    {f : X → ℝ} (hf : Measurable f)
    (h2 : ∀ P ∈ C, MemLp f 2 (P : Measure X)) :
    IsMinimumVarianceUnbiasedEstimator
      (fun P : C ↦ Measure.pi fun _ : Fin n ↦ ((P : ProbabilityMeasure X) : Measure X))
      (empiricalMean f)
      (fun P : C ↦ ∫ x, f x ∂((P : ProbabilityMeasure X) : Measure X)) := by
  refine isMinimumVarianceUnbiasedEstimator_pi_of_isCompleteStatistic_of_convex hc hconv ?_ ?_ ?_
  · exact IsUnbiasedEstimator.mk (measurable_empiricalMean hf)
      (fun P ↦ integrable_empiricalMean _ ((h2 P P.property).integrable one_le_two))
      (fun P ↦ integral_empiricalMean _ ((h2 P P.property).integrable one_le_two))
  · intro P
    rw [funext (empiricalMean_eq_finiteMean (n := n) f)]
    exact (h2 P P.property).finiteMean_pi
  · intro σ x
    rw [empiricalMean_eq_finiteMean, empiricalMean_eq_finiteMean]
    exact finiteMean_comp_equiv (R := ℝ) (f ∘ x) σ

end TauCeti
