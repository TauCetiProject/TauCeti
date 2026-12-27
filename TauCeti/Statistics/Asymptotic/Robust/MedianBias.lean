/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile.Median
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.AtomMixture

/-!
# The bias of medians and quantiles under contamination

Let `F` be a law on `ℝ` and `G = (1 - ε) F + ε H` its contamination by a law `H` with weight
`0 ≤ ε`. Whatever `H` is, the quantiles of `G` at a level `t` stay between two quantiles of `F`:

* `F.quantile ((t - ε) / (1 - ε)) ≤ G.quantile t` for `ε < t < 1`;
* `G.upperQuantile t ≤ F.upperQuantile (t / (1 - ε))` for `0 < t < 1 - ε`.

Both bounds are attained by point masses `H = δ_y`, the first when
`y ≤ F.quantile ((t - ε) / (1 - ε))` and the second when `F.upperQuantile (t / (1 - ε)) ≤ y`.

At `t = 1 / 2` this gives the maximal bias of the median for `ε < 1 / 2`: every median of `G` lies
in the interval from `F.quantile ((1 / 2 - ε) / (1 - ε))` to `F.upperQuantile (1 / (2 * (1 - ε)))`,
and both endpoints are medians of suitable contaminations. The upper quantile on the right is the
quantile when the cumulative distribution function of `F` is strictly increasing at interior levels.

## Main results

* `MeasureTheory.Measure.quantile_le_quantile_contamination`,
  `MeasureTheory.Measure.upperQuantile_contamination_le_upperQuantile`: the bounds at a level `t`.
* `MeasureTheory.Measure.quantile_contamination_dirac`,
  `MeasureTheory.Measure.upperQuantile_contamination_dirac`: the bounds are attained.
* `MeasureTheory.Measure.IsMedian.mem_Icc_of_contamination`,
  `MeasureTheory.Measure.median_mem_Icc_of_contamination`: the bounds for medians, without and
  with the assumption that the cumulative distribution function is strictly increasing.
* `MeasureTheory.Measure.isMedian_contamination_dirac_quantile`,
  `MeasureTheory.Measure.isMedian_contamination_dirac_upperQuantile`: the bounds for medians are
  attained.

## References

* P. J. Huber and E. M. Ronchetti, *Robust Statistics*, 2nd ed., Wiley, 2009, §4.2, (4.2),
  pp. 72–73 (for the standard normal law).
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.MeasureTheory

namespace MeasureTheory.Measure

variable {ε t y m : ℝ}

/-! ### The bounds at a general level -/

/-- **Lower bound for a contaminated quantile**: for `0 ≤ ε < t < 1` and any law `H`, the quantile
of `(1 - ε) F + ε H` at level `t` is at least the quantile of `F` at level `(t - ε) / (1 - ε)`. -/
theorem quantile_le_quantile_contamination (F H : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure H] (h0 : 0 ≤ ε) (hεt : ε < t) (ht : t < 1) :
    F.quantile ((t - ε) / (1 - ε)) ≤
      (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H).quantile t := by
  have hε : 0 < 1 - ε := by linarith
  rw [quantile_le_iff F (div_pos (by linarith) hε) ((div_lt_one hε).2 (by linarith)),
    div_le_iff₀ hε]
  have h := le_cdf_quantile (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H) ht
  rw [cdf_ofReal_smul_add_ofReal_smul h0 (hεt.trans ht).le F H] at h
  linarith [mul_le_of_le_one_right h0 (cdf_le_one H
    ((ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H).quantile t))]

/-- **Upper bound for a contaminated quantile**: for `0 ≤ ε`, `0 < t < 1 - ε` and any law `H`, the
upper quantile of `(1 - ε) F + ε H` at level `t` is at most the upper quantile of `F` at level
`t / (1 - ε)`. -/
theorem upperQuantile_contamination_le_upperQuantile (F H : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure H] (h0 : 0 ≤ ε) (ht0 : 0 < t) (ht : t < 1 - ε) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H).upperQuantile t ≤
      F.upperQuantile (t / (1 - ε)) := by
  have hε : 0 < 1 - ε := ht0.trans ht
  have hG := isProbabilityMeasure_ofReal_smul_add_ofReal_smul h0 (by linarith) F H
  set G := ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H with hGdef
  rw [le_upperQuantile_iff F (div_pos ht0 hε) ((div_lt_one hε).2 ht), le_div_iff₀ hε]
  have h := measureReal_Iio_upperQuantile_le G ht0
  rw [hGdef, measureReal_ofReal_smul_add_ofReal_smul_apply h0 (by linarith) F H, ← hGdef] at h
  linarith [mul_nonneg h0 (measureReal_nonneg (μ := H) (s := Iio (G.upperQuantile t)))]

/-- **The lower bound is attained**: for `0 ≤ ε < t`, contaminating `F` with a point mass at `y`,
not to the right of the quantile of `F` at level `(t - ε) / (1 - ε)`, gives a law whose quantile at
level `t` is that quantile of `F`. For `t > 1`, and for `t = 1` when the cumulative distribution
function of `F` does not reach `1`, both quantiles have the junk value `0`. -/
theorem quantile_contamination_dirac (F : Measure ℝ) [IsProbabilityMeasure F] (h0 : 0 ≤ ε)
    (hεt : ε < t) (hy : y ≤ F.quantile ((t - ε) / (1 - ε))) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y).quantile t =
      F.quantile ((t - ε) / (1 - ε)) := by
  rcases lt_or_ge 1 ε with h1 | h1
  · rw [quantile_of_one_lt _ (h1.trans hεt),
      quantile_of_nonpos F (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))]
  · rw [add_comm, ← atomMixture_def F y ⟨ε, h0, h1⟩]
    exact quantile_atomMixture_of_le_quantile hεt hy

/-- **The upper bound is attained**: for `0 ≤ ε < 1` and `t < 1 - ε`, contaminating `F` with a
point mass at `y`, not to the left of the upper quantile of `F` at level `t / (1 - ε)`, gives a law
whose upper quantile at level `t` is that upper quantile of `F`. For `t < 0`, and for `t = 0` when
the cumulative distribution function of `F` is positive, both have the junk value `0`. -/
theorem upperQuantile_contamination_dirac (F : Measure ℝ) [IsProbabilityMeasure F] (h0 : 0 ≤ ε)
    (h1 : ε < 1) (ht : t < 1 - ε) (hy : F.upperQuantile (t / (1 - ε)) ≤ y) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y).upperQuantile t =
      F.upperQuantile (t / (1 - ε)) := by
  rw [add_comm, ← atomMixture_def F y ⟨ε, h0, h1.le⟩]
  exact upperQuantile_atomMixture_of_upperQuantile_le
    (unitInterval.lt_one_iff_ne_one.1 (Subtype.mk_lt_mk.2 h1)) ht hy

/-! ### Medians -/

/-- **The contamination bound for the median**: for `0 ≤ ε < 1/2` and any law `H`, every median of
`(1 - ε) F + ε H` lies between the quantile of `F` at level `(1/2 - ε) / (1 - ε)` and the upper
quantile of `F` at level `1 / (2 (1 - ε))`. -/
theorem IsMedian.mem_Icc_of_contamination {F H : Measure ℝ} [IsProbabilityMeasure F]
    [IsProbabilityMeasure H] (hε : ε ∈ Ico (0 : ℝ) (1 / 2))
    (hm : (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H).IsMedian m) :
    m ∈ Icc (F.quantile ((1 / 2 - ε) / (1 - ε))) (F.upperQuantile (1 / (2 * (1 - ε)))) := by
  have hG := isProbabilityMeasure_ofReal_smul_add_ofReal_smul hε.1 (by linarith [hε.2]) F H
  rw [isMedian_iff_mem_Icc, ← one_div] at hm
  rw [← div_div]
  exact ⟨(quantile_le_quantile_contamination F H hε.1 hε.2 (by norm_num)).trans hm.1,
    hm.2.trans (upperQuantile_contamination_le_upperQuantile F H hε.1 (by norm_num)
      (by linarith [hε.2]))⟩

/-- The contamination bound for the median when the cumulative distribution function of `F` is
strictly increasing at interior levels: for `0 ≤ ε < 1/2` and any law `H`, every median of
`(1 - ε) F + ε H` lies between the quantiles of `F` at the levels `(1/2 - ε) / (1 - ε)` and
`1 / (2 (1 - ε))`. -/
theorem median_mem_Icc_of_contamination (F H : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure H] (hF : StrictMonoOn (cdf F) (cdf F ⁻¹' Ioo 0 1))
    (hε : ε ∈ Ico (0 : ℝ) (1 / 2))
    (hm : (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H).IsMedian m) :
    m ∈ Icc (F.quantile ((1 / 2 - ε) / (1 - ε))) (F.quantile (1 / (2 * (1 - ε)))) := by
  have hb : 1 / (2 * (1 - ε)) ∈ Ioo (0 : ℝ) 1 := by
    have := hε.2
    exact ⟨one_div_pos.2 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  rw [← upperQuantile_eq_quantile_of_continuousWithinAt F
    ((continuousOn_quantile F hF).continuousAt (isOpen_Ioo.mem_nhds hb)).continuousWithinAt]
  exact hm.mem_Icc_of_contamination hε

/-- The lower bound for contaminated medians is attained: if `0 ≤ ε < 1/2` and `y` is at most the
quantile of `F` at level `(1/2 - ε) / (1 - ε)`, then that quantile is a median of
`(1 - ε) F + ε δ_y`. -/
theorem isMedian_contamination_dirac_quantile (F : Measure ℝ) [IsProbabilityMeasure F]
    (h0 : 0 ≤ ε) (hε : ε < 1 / 2) (hy : y ≤ F.quantile ((1 / 2 - ε) / (1 - ε))) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y).IsMedian
      (F.quantile ((1 / 2 - ε) / (1 - ε))) := by
  have := isProbabilityMeasure_ofReal_smul_add_ofReal_smul h0 (by linarith) F (dirac y)
  rw [one_div] at hy ⊢
  rw [← quantile_contamination_dirac F h0 (by linarith) hy]
  exact isMedian_quantile_half _

/-- The upper bound for contaminated medians is attained: if `0 ≤ ε < 1/2` and `y` is at least the
upper quantile of `F` at level `1 / (2 (1 - ε))`, then that upper quantile is a median of
`(1 - ε) F + ε δ_y`. -/
theorem isMedian_contamination_dirac_upperQuantile (F : Measure ℝ) [IsProbabilityMeasure F]
    (h0 : 0 ≤ ε) (hε : ε < 1 / 2) (hy : F.upperQuantile (1 / (2 * (1 - ε))) ≤ y) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y).IsMedian
      (F.upperQuantile (1 / (2 * (1 - ε)))) := by
  have := isProbabilityMeasure_ofReal_smul_add_ofReal_smul h0 (by linarith) F (dirac y)
  rw [← div_div, one_div] at hy ⊢
  rw [← upperQuantile_contamination_dirac F h0 (by linarith) (by linarith) hy]
  exact isMedian_upperQuantile_half _

end MeasureTheory.Measure
