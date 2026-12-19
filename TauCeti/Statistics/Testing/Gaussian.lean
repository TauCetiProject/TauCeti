/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Statistics.Testing.MonotoneLikelihoodRatio
public import TauCeti.Statistics.Testing.Unbiased
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Tilted

/-!
# Optimal Gaussian z-tests

For one observation from a Gaussian location family of known positive variance, the upper
tail test is uniformly most powerful against larger means. The equal-tail test is uniformly
most powerful among unbiased tests against all other means. Both attain the specified
size at the null mean. Critical values use quantiles on the observation scale.

The one-sided result uses the Karlin–Rubin theorem. For the two-sided result, symmetry
gives the first moment constraint and the Gaussian tilt identifies the natural parameter
with the mean divided by the variance.

## References

* M. J. Schervish, *Theory of Statistics* (1995), Theorem 4.56 and Corollary 4.109.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti

open Probability

variable {v : ℝ≥0} {α : ℝ}

/-- The upper Gaussian quantile gives exact size at the boundary of the one-sided null. -/
theorem integral_thresholdTest_gaussianReal (m : ℝ) (hv : v ≠ 0) (hα : α ∈ Ioo 0 1) :
    ∫ x, thresholdTest id ((gaussianReal m v).quantile (1 - α)) 0 x ∂gaussianReal m v = α := by
  have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hα.1, hα.2]
  rw [integral_thresholdTest (measurableSet_Ioi.preimage measurable_id).nullMeasurableSet
    ((measurableSet_singleton _).preimage measurable_id).nullMeasurableSet
    (measure_ne_top _ _) (measure_ne_top _ _), preimage_id, zero_mul, add_zero,
    Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_quantile_gaussianReal _ hv hu, sub_sub_cancel]

/-- The upper one-sided z-test is uniformly most powerful for testing a mean at most
`m` against a larger mean, with nondecreasing power throughout the location family. -/
theorem isUniformlyMostPowerfulTest_gaussianReal (m : ℝ) (hv : v ≠ 0) (hα : α ∈ Ioo 0 1) :
    let P := fun θ ↦ gaussianReal θ v
    let φ := thresholdTest id ((gaussianReal m v).quantile (1 - α)) 0
    IsUniformlyMostPowerfulTest P (Iic m) (Ioi m) α φ ∧ Monotone (testPower P φ) := by
  refine isUniformlyMostPowerfulTest_of_monotone_likelihood_ratio _ volume
    (fun θ ↦ gaussianPDFReal θ v) (fun θ ↦ ?_)
    (fun θ ↦ ae_of_all _ fun x ↦ gaussianPDFReal_pos θ v x hv) id measurable_id
    (fun a b hab ↦ ?_) m _ _ _ (by simp) (integral_thresholdTest_gaussianReal m hv hα)
  · exact hasDensity_def.mpr ⟨measurable_gaussianPDFReal _ _,
      ae_of_all _ fun x ↦ (gaussianPDFReal_pos θ v x hv).le,
      by rw [gaussianReal_of_var_ne_zero _ hv, gaussianPDF_def]⟩
  · let t := (b - a) / (v : ℝ)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab.le) v.coe_nonneg
    have hb : a + v * t = b := by
      rw [mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr hv), add_sub_cancel]
    refine ⟨fun x ↦ Real.exp (t * x) / Real.exp (a * t + v * t ^ 2 / 2),
      fun x y hxy ↦ div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy ht)) (Real.exp_pos _).le,
      ae_of_all _ fun x ↦ ?_⟩
    rw [div_eq_iff (gaussianPDFReal_pos a v x hv).ne', mul_comm,
      id_eq, gaussianPDFReal_mul_exp_div_mgf, hb]

/-- The two-sided z-test has exact size at the null mean. -/
theorem integral_thresholdTest_abs_sub_gaussianReal (m : ℝ) (hv : v ≠ 0)
    (hα : α ∈ Ioo 0 1) :
    ∫ x, thresholdTest (fun y ↦ |y - m|) ((gaussianReal 0 v).quantile (1 - α / 2)) 0 x
      ∂gaussianReal m v = α := by
  let q := (gaussianReal 0 v).quantile (1 - α / 2)
  have hu : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hα.1, hα.2]
  have hq : 0 ≤ q := by
    apply (strictMono_cdf_gaussianReal 0 hv).le_iff_le.mp
    rw [cdf_gaussianReal_self _ hv, cdf_quantile_gaussianReal _ hv hu]
    linarith [hα.2]
  have hT : Measurable (fun y : ℝ ↦ |y - m|) := by fun_prop
  have hmap : (gaussianReal m v).map (fun y ↦ |y - m|) =
      (gaussianReal 0 v).map (|·|) := by
    rw [← Function.comp_def (|·|) (fun y : ℝ ↦ y - m),
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const, sub_self]
  rw [integral_thresholdTest (measurableSet_Ioi.preimage hT).nullMeasurableSet
    ((measurableSet_singleton _).preimage hT).nullMeasurableSet (measure_ne_top _ _)
    (measure_ne_top _ _), zero_mul, add_zero, ← map_measureReal_apply hT measurableSet_Ioi,
    hmap, Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.cdf_map_abs_of_isNegInvariant _ hq,
    cdf_quantile_gaussianReal _ hv hu]
  ring

private theorem integral_mul_two_tail (m q : ℝ) (v : ℝ≥0) :
    let φ := thresholdTest (fun y ↦ |y - m|) q 0
    ∫ x, x * φ x ∂gaussianReal m v = (∫ x, φ x ∂gaussianReal m v) * m := by
  intro φ
  have hφ : IsStatisticalTest φ := isStatisticalTest_thresholdTest
    (by fun_prop) q (by simp)
  have hz := IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal m v)
    (f := fun z ↦ z * thresholdTest abs q 0 z)
    (fun z ↦ by simp only [thresholdTest_apply, abs_neg, neg_mul])
  simp only [id_eq, integral_id_gaussianReal] at hz
  have hzero : ∫ x, (x - m) * φ x ∂gaussianReal m v = 0 := by
    simpa only [φ, thresholdTest_apply] using hz
  have hi : Integrable (fun x ↦ x * φ x) (gaussianReal m v) := by
    simpa only [id_eq, mul_comm] using hφ.integrable_mul
      (μ := gaussianReal m v) IsGaussian.integrable_id
  simp only [sub_mul] at hzero
  rw [integral_sub hi ((hφ.integrable _).const_mul m), integral_const_mul,
    sub_eq_zero, mul_comm m] at hzero
  exact hzero

/-- The equal-tail z-test is uniformly most powerful among unbiased level-`α` tests
of the point null `m` against all other Gaussian means of the same known variance. -/
theorem isUniformlyMostPowerfulUnbiasedTest_gaussianReal (m : ℝ) (hv : v ≠ 0)
    (hα : α ∈ Ioo 0 1) :
    IsUniformlyMostPowerfulUnbiasedTest (fun θ ↦ gaussianReal θ v) {m} {θ | θ ≠ m} α
      (thresholdTest (fun x ↦ |x - m|) ((gaussianReal 0 v).quantile (1 - α / 2)) 0) := by
  let q := (gaussianReal 0 v).quantile (1 - α / 2)
  let φ := thresholdTest (fun x ↦ |x - m|) q 0
  -- Every mean occurs exactly once as the mean of a tilt of the centered law.
  let e := (Equiv.Set.univ ℝ).trans (Equiv.mulLeft₀ (v : ℝ) (NNReal.coe_ne_zero.mpr hv))
  obtain ⟨η₀, hη⟩ := e.surjective m
  have hlaw (η : ↥(univ : Set ℝ)) :
      exponentialFamilyMeasure (gaussianReal 0 v) id η.val = gaussianReal (e η) v := by
    simp only [exponentialFamilyMeasure_def, Real.inner_apply, id_eq,
      gaussianReal_tilted_mul, zero_add]
    simp [e]
  have hU : univ ⊆ naturalParameterSpace (gaussianReal 0 v) id := by
    rw [naturalParameterSpace_eq_integrableExpSet, integrableExpSet_id_gaussianReal]
  have h := isUniformlyMostPowerfulUnbiasedTest_of_two_tail_moment_constraints
    (gaussianReal 0 v) id measurable_id univ isOpen_univ hU η₀ α (m - q) (m + q) 0 0
    (by simp) (by simp)
  have htest (x : ℝ) : (if x < m - q ∨ m + q < x then (1 : ℝ) else 0) = φ x := by
    simp only [φ, thresholdTest_apply, ite_self, lt_abs]
    grind
  simp only [id_eq, ite_self, htest, hlaw, hη, testPower_def,
    integral_id_gaussianReal] at h
  have hs : ∫ x, φ x ∂gaussianReal m v = α :=
    integral_thresholdTest_abs_sub_gaussianReal m hv hα
  have hm : ∫ x, x * φ x ∂gaussianReal m v = α * m :=
    (integral_mul_two_tail m q v).trans (congrArg (· * m) hs)
  have hopt := h hs hm
  have heq (η) : e η = m ↔ η = η₀ := by rw [← hη, e.injective.eq_iff]
  -- Reindex the level, unbiasedness and power comparisons together.
  simpa only [isUniformlyMostPowerfulUnbiasedTest_iff, hasTestLevel_iff,
    e.surjective.forall, mem_singleton_iff, mem_ofPred_eq, ne_eq, heq, testPower_def, φ, q]
    using hopt

end TauCeti
