/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Statistics.Samples.EmpiricalCdf
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Moments.Variance
import TauCeti.Statistics.Nonparametric.CramerVonMises

/-!
# Watson's goodness-of-fit statistic

For a probability law `P` on the real line and a sample of size `n`, let `G` be the empirical
distribution function minus the distribution function of `P`. Watson's statistic
`MeasureTheory.Measure.watsonU2` is `n ∫ (G - ∫ G dP)² dP`. Centering `G` makes Watson's
statistic invariant under adding a constant to `G`, unlike the Cramér–von Mises statistic.
For circular data this makes the choice of origin immaterial (Watson 1961).
For the same finite sample `x`, `P.watsonU2 x` and `TauCeti.cvmStatistic P x` use the same
discrepancy `G`. Both statistics vanish on the empty sample.

The pointwise transport proof follows
`MeasureTheory.Measure.cvmStatistic_eq_cvmStatistic_cdf_comp` in
`TauCeti.Statistics.Nonparametric.CramerVonMises`. It uses the same almost-everywhere
comparison of the discrepancies to transport the variance of `G` along the CDF.

## Main results

* `MeasureTheory.Measure.watsonU2_eq_card_mul_variance` expresses the statistic as `n` times the
  variance of `G`.
* `MeasureTheory.Measure.watsonU2_nonneg` gives nonnegativity for any measure.
* `MeasureTheory.Measure.measurable_watsonU2` gives measurability in the sample for any
  s-finite measure on the real line.
* `MeasureTheory.Measure.watsonU2_eq_watsonU2_cdf_comp` shows that for a continuous CDF
  `F`, applying `F` to each observation and using the uniform law on `[0, 1]` preserves the
  statistic for every sample, even when observations lie in a flat interval of `F`.
* `MeasureTheory.Measure.map_watsonU2_pi` gives the same reference law for all i.i.d.
  samples of a given size from probability laws with continuous CDFs.

## References

* G. S. Watson, *Goodness-of-fit tests on a circle*, Biometrika 48 (1961), 109–114.
* E. García-Portugués and T. Verdebout, *An overview of uniformity tests on the hypersphere*,
  §2.2, arXiv:1804.00286.
-/

public section

open MeasureTheory ProbabilityTheory Set

variable {κ : Type*} [Fintype κ]

namespace MeasureTheory.Measure

open TauCeti

/-- **Watson's statistic** for a finite sample. For a probability law `P` this is the sample
size times the mean square of the centered difference of the empirical and population
distribution functions. -/
noncomputable def watsonU2 (P : Measure ℝ) (x : κ → ℝ) : ℝ :=
  Fintype.card κ * centralMoment (empiricalCdf x - ⇑(cdf P)) 2 P

/-- The centered integral defining Watson's statistic. -/
theorem watsonU2_def (P : Measure ℝ) (x : κ → ℝ) :
    watsonU2 P x = Fintype.card κ * ∫ t, (empiricalCdf x t - cdf P t -
      ∫ s, (empiricalCdf x s - cdf P s) ∂P) ^ 2 ∂P := by
  simp only [watsonU2, centralMoment, Pi.pow_apply, Pi.sub_apply]

/-- Watson's statistic vanishes on the empty sample. -/
@[simp]
theorem watsonU2_of_isEmpty [IsEmpty κ] (P : Measure ℝ) (x : κ → ℝ) :
    watsonU2 P x = 0 := by
  simp [watsonU2_def]

/-- Watson's statistic is the sample size times the variance of the CDF discrepancy. -/
theorem watsonU2_eq_card_mul_variance (P : Measure ℝ) (x : κ → ℝ) :
    watsonU2 P x = Fintype.card κ * Var[empiricalCdf x - ⇑(cdf P); P] := by
  rw [watsonU2, centralMoment_two_eq_variance
    (P.measurable_uncurry_empiricalCdf_sub_cdf.of_uncurry_left (x := x)).aemeasurable]

/-- Watson's statistic is nonnegative for every measure and every finite sample. -/
theorem watsonU2_nonneg (P : Measure ℝ) (x : κ → ℝ) : 0 ≤ watsonU2 P x := by
  rw [watsonU2_eq_card_mul_variance]
  exact mul_nonneg (Nat.cast_nonneg _) (variance_nonneg _ _)

/-- Watson's statistic is measurable in the sample for any s-finite measure on the real line. -/
@[fun_prop]
theorem measurable_watsonU2 (P : Measure ℝ) [SFinite P] :
    Measurable (watsonU2 P : (κ → ℝ) → ℝ) := by
  rw [funext (watsonU2_eq_card_mul_variance P (κ := κ))]
  refine measurable_const.mul ?_
  simpa only [variance, Function.uncurry_def] using
    (Probability.measurable_evariance_prod_right (π := P)
      (P.measurable_uncurry_empiricalCdf_sub_cdf (κ := κ))).ennreal_toReal

/-- For a probability law with continuous CDF, applying the CDF to every observation gives
the same Watson statistic against the uniform law on `[0, 1]`, for every sample. -/
theorem watsonU2_eq_watsonU2_cdf_comp (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    watsonU2 P x = watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ cdf P (x i)) := by
  have := (continuous_cdf_iff P).mp hP
  rw [watsonU2_eq_card_mul_variance, watsonU2_eq_card_mul_variance,
    ← (realMod0MeasureIso P).measurePreserving.variance_fun_comp
      ((measurable_uncurry_empiricalCdf_sub_cdf _).of_uncurry_left
        (x := fun i ↦ cdf P (x i))).aemeasurable]
  refine congrArg _ (variance_congr ?_)
  filter_upwards [empiricalCdf_cdf_comp_ae_eq P hP x] with t ht
  simp only [Pi.sub_apply, realMod0MeasureIso_toFun, ht,
    Probability.cdf_volume_restrict_Icc_zero_one ⟨cdf_nonneg P t, cdf_le_one P t⟩]

/-- **Watson's statistic is distribution-free.** For i.i.d. observations from a probability
law with continuous CDF, its law equals that of the uniform statistic for an i.i.d. uniform
sample of the same size. -/
theorem map_watsonU2_pi (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Continuous (cdf P)) :
    (Measure.pi fun _ : κ ↦ P).map (watsonU2 P) =
      (Measure.pi fun _ : κ ↦ volume.restrict (Icc (0 : ℝ) 1)).map
        (watsonU2 (volume.restrict (Icc (0 : ℝ) 1))) := by
  have := (continuous_cdf_iff P).mp hP
  have h := measurePreserving_pi (fun _ : κ ↦ P) _ fun _ ↦ (realMod0MeasureIso P).measurePreserving
  rw [← h.map_eq, Measure.map_map (measurable_watsonU2 _) h.measurable, Function.comp_def,
    realMod0MeasureIso_toFun, funext (watsonU2_eq_watsonU2_cdf_comp (κ := κ) P hP)]

end MeasureTheory.Measure
