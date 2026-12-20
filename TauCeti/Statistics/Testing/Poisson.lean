/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.Testing.Threshold
public import TauCeti.Statistics.Testing.Conditional
public import TauCeti.Probability.Distributions.Multinomial.Marginal
public import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Poisson.Transforms
import TauCeti.Probability.Distributions.Tilted
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Geometry.Convex.ConvexSpace.NNReal
import Mathlib.MeasureTheory.Function.Floor

/-!
# The conditional binomial test for two Poisson rates

For two independent Poisson counts with positive rates, test whether the first rate is at
most the second. At equal rates, conditional on a total of `n`, the first count has law
`Bin(n, 1/2)`. A randomized upper threshold calibrated under this law has exact conditional
size even for the total zero.

The first count and the total have natural parameters given by the log rate ratio and the
log of the second rate. This identifies the test as a conditional one-sided test in an
exponential family, so it is uniformly most powerful among unbiased tests
(Schervish, *Theory of Statistics*, Theorem 4.124, pp. 268–269).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Convexity
open scoped NNReal RealInnerProductSpace

namespace TauCeti

open Probability

/-- The conditional binomial test rejects for large first counts, with critical value
`c n` and probability `γ n` of rejection at equality when the total is `n`. -/
def conditionalBinomialTest (c γ : ℕ → ℝ) (x : Fin 2 → ℕ) : ℝ :=
  thresholdTest Nat.cast (c (∑ i, x i)) (γ (∑ i, x i)) (x 0)

/-- At a given pair of counts the test is the threshold test for their total. -/
theorem conditionalBinomialTest_apply (c γ : ℕ → ℝ) (x : Fin 2 → ℕ) :
    conditionalBinomialTest c γ x =
      thresholdTest Nat.cast (c (∑ i, x i)) (γ (∑ i, x i)) (x 0) := (rfl)

variable {c γ : ℕ → ℝ} {α : ℝ}

/-- Valid randomization probabilities give a statistical test on the count pairs. -/
theorem isStatisticalTest_conditionalBinomialTest (hγ : ∀ n, γ n ∈ Icc 0 1) :
    IsStatisticalTest (conditionalBinomialTest c γ) := by
  refine .mk (.of_discrete) fun x ↦ ?_
  rw [conditionalBinomialTest_apply]
  exact thresholdTest_mem_Icc (hγ _) _

/-- At every common rate, the conditional rejection probability given the total is
the prescribed binomial size. This also holds at rate zero. -/
theorem condExp_conditionalBinomialTest (r : ℝ≥0) (hγ : ∀ n, γ n ∈ Icc 0 1)
    (hsize : ∀ n, ∫ k, thresholdTest Nat.cast (c n) (γ n) k
      ∂binomial n unitInterval.half = α) :
    let P := Measure.pi fun _ : Fin 2 ↦ poissonMeasure r
    P[conditionalBinomialTest c γ | MeasurableSpace.comap
      (fun x : Fin 2 → ℕ ↦ ∑ i, x i) inferInstance] =ᵐ[P] fun _ ↦ α := by
  intro P
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq Measurable.of_discrete
    ((isStatisticalTest_conditionalBinomialTest hγ).integrable P)
    (integrable_const α) aestronglyMeasurable_const fun n ↦ ?_).symm
  let p := (StdSimplex.barycenter : StdSimplex ℝ (Fin 2)).toNNReal
  have := isProbabilityMeasure_multinomialMeasure n p
  have hp : p.multinomialCellProbability 0 = unitInterval.half := by
    ext
    norm_num [p, StdSimplex.weights_barycenter_apply]
  have hr : P.restrict {x | ∑ i, x i = n} =
      poissonMeasure (2 * r) {n} • multinomialMeasure n p := by
    simpa [p, mul_right_comm (2 : ℝ≥0) r, weights_toNNReal_barycenter_apply] using
      restrict_pi_poissonMeasure_mul_weights (2 * r) p n
  let f : ℕ → ℝ := thresholdTest Nat.cast (c n) (γ n)
  have he : ∫ x, f (x 0) ∂multinomialMeasure n p = α := by
    rw [← integral_map (φ := fun x : Fin 2 → ℕ ↦ x 0) Measurable.of_discrete.aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable, map_eval_multinomialMeasure, hp]
    exact hsize n
  rw [Set.preimage_singleton]
  refine Eq.trans ?_ (setIntegral_congr_fun MeasurableSet.of_discrete
    (f := fun x ↦ f (x 0)) (fun x hx ↦ ?_))
  · rw [hr, integral_smul_measure, integral_smul_measure, he, integral_const, probReal_univ,
      one_smul]
  · rw [conditionalBinomialTest_apply, (mem_ofPred.mp hx)]

private lemma poissonPair_inner (p : WithLp 2 (ℝ × ℝ)) (x : Fin 2 → ℕ) :
    ⟪p, WithLp.toLp 2 ((x 0 : ℝ), ((∑ i, x i : ℕ) : ℝ))⟫ =
      ∑ i, ![p.ofLp.1 + p.ofLp.2, p.ofLp.2] i * (x i : ℝ) := by
  simp [WithLp.prod_inner_apply, Fin.sum_univ_two]
  ring

private lemma poissonPair_family (p : WithLp 2 (ℝ × ℝ)) :
    exponentialFamilyMeasure (Measure.pi fun _ : Fin 2 ↦ poissonMeasure 1)
      (fun x ↦ WithLp.toLp 2 ((x 0 : ℝ), ((∑ i, x i : ℕ) : ℝ))) p =
      Measure.pi fun i ↦ poissonMeasure
        (Real.exp (![p.ofLp.1 + p.ofLp.2, p.ofLp.2] i)).toNNReal := by
  rw [exponentialFamilyMeasure_def]
  simp_rw [poissonPair_inner]
  rw [← Measure.pi_tilted (fun _ : Fin 2 ↦ poissonMeasure 1)
    (f := fun i k ↦ ![p.ofLp.1 + p.ofLp.2, p.ofLp.2] i * k)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)]
  simp_rw [poissonMeasure_tilted_mul, one_mul]

private lemma poissonPair_umpu (hγ : ∀ n, γ n ∈ Icc 0 1)
    (hsize : ∀ n, ∫ k, thresholdTest Nat.cast (c n) (γ n) k
      ∂binomial n unitInterval.half = α) :
    IsUniformlyMostPowerfulUnbiasedTest
      (fun p : (univ : Set (WithLp 2 (ℝ × ℝ))) ↦ Measure.pi fun i ↦
        poissonMeasure (Real.exp (![p.val.ofLp.1 + p.val.ofLp.2, p.val.ofLp.2] i)).toNNReal)
      {p | p.val.ofLp.1 ≤ 0} {p | 0 < p.val.ofLp.1} α (conditionalBinomialTest c γ) := by
  let ν := Measure.pi fun _ : Fin 2 ↦ poissonMeasure 1
  let T := fun x : Fin 2 → ℕ ↦ (x 0 : ℝ)
  let N := fun x : Fin 2 → ℕ ↦ ∑ i, x i
  let S := (Nat.cast : ℕ → ℝ) ∘ N
  have hU : univ ⊆ naturalParameterSpace ν (fun x ↦ WithLp.toLp 2 (T x, S x)) := by
    intro p _
    rw [mem_naturalParameterSpace]
    simp only [T, S, N, Function.comp_apply, poissonPair_inner]
    simpa only [one_mul] using integrable_exp_mul_sum_mul_natCast_pi_poissonMeasure
      (fun _ : Fin 2 ↦ 1) ![p.ofLp.1 + p.ofLp.2, p.ofLp.2] 1
  -- Extend the cutoffs to real totals by taking floors. On counts this has no effect.
  have h := isUniformlyMostPowerfulUnbiasedTest_conditional_one_sided ν T S
    .of_discrete .of_discrete univ isOpen_univ hU 0 ⟨0, mem_univ _⟩ (by simp) α
    (c ∘ Nat.floor) (γ ∘ Nat.floor) (Measurable.of_discrete.comp Nat.measurable_floor)
    (Measurable.of_discrete.comp Nat.measurable_floor) (fun _ ↦ hγ _)
  have he : (fun x ↦ if (c ∘ Nat.floor) (S x) < T x then (1 : ℝ)
      else if T x = (c ∘ Nat.floor) (S x) then (γ ∘ Nat.floor) (S x) else 0) =
      conditionalBinomialTest c γ := by
    ext x
    simp only [Function.comp_apply, Nat.floor_natCast, T, S, N,
      conditionalBinomialTest_apply, thresholdTest_apply]
  have hm : MeasurableSpace.comap S inferInstance = MeasurableSpace.comap N inferInstance := by
    unfold S
    rw [← MeasurableSpace.comap_comp, MeasurableEmbedding.natCast.comap_eq]
  dsimp only at h
  rw [he, hm] at h
  simp only [ν, T, S, N, Function.comp_apply, poissonPair_family] at h
  apply h
  have hz (i : Fin 2) : ![(0 : ℝ), 0] i = 0 := by fin_cases i <;> rfl
  have hzero : (Measure.pi fun i : Fin 2 ↦
      poissonMeasure (Real.exp (![(0 : ℝ) + 0, 0] i)).toNNReal) = ν := by
    simp only [zero_add, hz, Real.exp_zero, Real.toNNReal_one, ν]
  simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero]
  rw [hzero]
  exact condExp_conditionalBinomialTest 1 hγ hsize

/-- **Conditional binomial test for two Poisson rates** (Schervish, Theorem 4.124).
An upper threshold calibrated to size `α` under `Bin(n, 1/2)` for each `n` is uniformly most
powerful unbiased for the null that the first rate is at most the second, against a larger
first rate. -/
theorem isUniformlyMostPowerfulUnbiasedTest_conditionalBinomialTest
    (hγ : ∀ n, γ n ∈ Icc 0 1)
    (hsize : ∀ n, ∫ k, thresholdTest Nat.cast (c n) (γ n) k
      ∂binomial n unitInterval.half = α) :
    IsUniformlyMostPowerfulUnbiasedTest
      (fun r : Fin 2 → Ioi (0 : ℝ≥0) ↦ Measure.pi fun i ↦ poissonMeasure (r i).val)
      {r | r 0 ≤ r 1} {r | r 1 < r 0} α (conditionalBinomialTest c γ) := by
  let rates : ↥(univ : Set (WithLp 2 (ℝ × ℝ))) → Fin 2 → Ioi (0 : ℝ≥0) :=
    fun p i ↦ ⟨(Real.exp (![p.val.ofLp.1 + p.val.ofLp.2, p.val.ofLp.2] i)).toNNReal,
      Real.toNNReal_pos.mpr (Real.exp_pos _)⟩
  have hs : Function.Surjective rates := by
    intro r
    let a := Real.log (r 0).val
    let b := Real.log (r 1).val
    refine ⟨⟨WithLp.toLp 2 (a - b, b), mem_univ _⟩, ?_⟩
    have hr (i : Fin 2) : 0 < ((r i).val : ℝ) := NNReal.coe_pos.mpr (r i).property
    funext i
    apply Subtype.ext
    fin_cases i <;> simp [rates, a, b, Real.exp_log (hr _)]
  have hle (p) : rates p 0 ≤ rates p 1 ↔ p.val.ofLp.1 ≤ 0 := by
    rw [Subtype.mk_le_mk, ← NNReal.coe_le_coe]
    simp [Real.exp_nonneg]
  have hlt (p) : rates p 1 < rates p 0 ↔ 0 < p.val.ofLp.1 := by
    simp only [← not_le, hle]
  refine IsUniformlyMostPowerfulUnbiasedTest.of_comp_surjective ?_ hs
  simp only [Set.preimage_ofPred_eq, hle, hlt, Function.comp_def, rates]
  exact poissonPair_umpu hγ hsize

/-- For every interior level there is a UMPU conditional binomial test with critical
values given by fair binomial quantiles. The randomization at each total attains the
requested size exactly, including at atoms of the binomial law. -/
theorem exists_isUniformlyMostPowerfulUnbiasedTest_conditionalBinomialTest
    (hα : α ∈ Ioo 0 1) :
    let q := fun n ↦ ((binomial n unitInterval.half).map (Nat.cast : ℕ → ℝ)).quantile (1 - α)
    ∃ γ : ℕ → ℝ, (∀ n, γ n ∈ Icc 0 1) ∧
      (∀ n, ∫ k, thresholdTest Nat.cast (q n) (γ n) k ∂binomial n unitInterval.half = α) ∧
      IsUniformlyMostPowerfulUnbiasedTest
        (fun r : Fin 2 → Ioi (0 : ℝ≥0) ↦ Measure.pi fun i ↦ poissonMeasure (r i).val)
        {r | r 0 ≤ r 1} {r | r 1 < r 0} α (conditionalBinomialTest q γ) := by
  intro q
  choose γ hγ hsize using fun n ↦ exists_integral_thresholdTest_quantile_eq
    (P := binomial n unitInterval.half) (T := Nat.cast) Measurable.of_discrete.aemeasurable hα
  exact ⟨γ, hγ, hsize, isUniformlyMostPowerfulUnbiasedTest_conditionalBinomialTest hγ hsize⟩

end TauCeti
