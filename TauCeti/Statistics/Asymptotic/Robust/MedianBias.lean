/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile.Median
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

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

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

variable {ε t y m : ℝ}

/-- The mass of a set under `(1 - ε) F + ε H` for `ε ≤ 1`. The negative part of `ε` is cut off in
the weight of `H`. -/
private theorem measureReal_contamination (F H : Measure ℝ) [IsFiniteMeasure F]
    [IsFiniteMeasure H] (h1 : ε ≤ 1) (s : Set ℝ) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H).real s =
      (1 - ε) * F.real s + max ε 0 * H.real s := by
  rw [TauCeti.MeasureTheory.measureReal_smul_add_smul_apply,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal']

private theorem isProbabilityMeasure_contamination (F H : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure H] (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H) :=
  TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
    (by rw [← ENNReal.ofReal_add (sub_nonneg.2 h1) h0, sub_add_cancel, ENNReal.ofReal_one]) F H

/-- The cumulative distribution function of a contaminated law. -/
private theorem cdf_contamination (F H : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure H] (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : ℝ) :
    cdf (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H) x =
      (1 - ε) * cdf F x + ε * cdf H x := by
  have := isProbabilityMeasure_contamination F H h0 h1
  simp only [cdf_eq_real, measureReal_contamination F H h1, max_eq_left h0]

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
  rw [cdf_contamination F H h0 (hεt.trans ht).le] at h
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
  have hG := isProbabilityMeasure_contamination F H h0 (by linarith)
  set G := ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H with hGdef
  rw [le_upperQuantile_iff F (div_pos ht0 hε) ((div_lt_one hε).2 ht), le_div_iff₀ hε]
  have h := measureReal_Iio_upperQuantile_le G ht0
  rw [hGdef, measureReal_contamination F H (by linarith), max_eq_left h0, ← hGdef] at h
  linarith [mul_nonneg h0 (measureReal_nonneg (μ := H) (s := Iio (G.upperQuantile t)))]

/-- **The lower bound is attained**: for `0 ≤ ε < t`, contaminating `F` with a point mass at `y`,
not to the right of the quantile of `F` at level `(t - ε) / (1 - ε)`, gives a law whose quantile at
level `t` is that quantile of `F`. For `t > 1`, and for `t = 1` when the cumulative distribution
function of `F` does not reach `1`, both quantiles have the junk value `0`. -/
theorem quantile_contamination_dirac (F : Measure ℝ) [IsProbabilityMeasure F] (h0 : 0 ≤ ε)
    (hεt : ε < t) (hy : y ≤ F.quantile ((t - ε) / (1 - ε))) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y).quantile t =
      F.quantile ((t - ε) / (1 - ε)) := by
  rcases le_or_gt 1 ε with h1 | h1
  · rw [quantile_of_one_lt _ (h1.trans_lt hεt),
      quantile_of_nonpos F (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))]
  have hε : 0 < 1 - ε := by linarith
  refine quantile_eq_of_le_cdf_iff _ _ fun x => ?_
  rw [cdf_contamination F _ h0 h1.le, div_le_iff₀ hε]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · linarith [mul_le_of_le_one_right h0 (cdf_le_one (dirac y) x)]
  · have hx : y ≤ x := by
      rw [← div_le_iff₀ hε] at h
      exact hy.trans ((quantile_le_iff_of_nonempty F (div_pos (by linarith) hε) ⟨x, h⟩).2 h)
    have hd : cdf (dirac y) x = 1 := by simp [cdf_eq_real, measureReal_def, hx]
    rw [hd]
    linarith

/-- **The upper bound is attained**: for `0 ≤ ε < 1` and `t < 1 - ε`, contaminating `F` with a
point mass at `y`, not to the left of the upper quantile of `F` at level `t / (1 - ε)`, gives a law
whose upper quantile at level `t` is that upper quantile of `F`. For `t < 0`, and for `t = 0` when
the cumulative distribution function of `F` is positive, both have the junk value `0`. -/
theorem upperQuantile_contamination_dirac (F : Measure ℝ) [IsProbabilityMeasure F] (h0 : 0 ≤ ε)
    (h1 : ε < 1) (ht : t < 1 - ε) (hy : F.upperQuantile (t / (1 - ε)) ≤ y) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y).upperQuantile t =
      F.upperQuantile (t / (1 - ε)) := by
  have hε : 0 < 1 - ε := by linarith
  rw [upperQuantile_def] at hy
  rw [upperQuantile_def, upperQuantile_def]
  set S := {x | t / (1 - ε) < cdf F x} with hS
  have hne : S.Nonempty := nonempty_setOf_lt_cdf F ((div_lt_one hε).2 ht)
  have hsub : S ⊆ {x | t < cdf (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y) x} := by
    intro x hx
    rw [hS, mem_ofPred_eq, div_lt_iff₀ hε] at hx
    rw [mem_ofPred_eq, cdf_contamination F _ h0 h1.le]
    linarith [mul_nonneg h0 (cdf_nonneg (dirac y) x)]
  by_cases hb : BddBelow S
  · have hle : ∀ x, t < cdf (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y) x →
        sInf S ≤ x := fun x hx => by
      rcases le_or_gt y x with hyx | hyx
      · exact hy.trans hyx
      · have hd : cdf (dirac y) x = 0 := by simp [cdf_eq_real, measureReal_def, hyx]
        rw [cdf_contamination F _ h0 h1.le, hd, mul_zero, add_zero] at hx
        exact csInf_le hb (by rwa [hS, mem_ofPred_eq, div_lt_iff₀ hε, mul_comm])
    exact le_antisymm (csInf_le_csInf ⟨_, hle⟩ hne hsub) (le_csInf (hne.mono hsub) hle)
  · rw [Real.sInf_of_not_bddBelow hb, Real.sInf_of_not_bddBelow fun h => hb (h.mono hsub)]

/-! ### Medians -/

/-- **The contamination bound for the median**: for `0 ≤ ε < 1/2` and any law `H`, every median of
`(1 - ε) F + ε H` lies between the quantile of `F` at level `(1/2 - ε) / (1 - ε)` and the upper
quantile of `F` at level `1 / (2 (1 - ε))`. -/
theorem IsMedian.mem_Icc_of_contamination {F H : Measure ℝ} [IsProbabilityMeasure F]
    [IsProbabilityMeasure H] (hε : ε ∈ Ico (0 : ℝ) (1 / 2))
    (hm : (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • H).IsMedian m) :
    m ∈ Icc (F.quantile ((1 / 2 - ε) / (1 - ε))) (F.upperQuantile (1 / (2 * (1 - ε)))) := by
  have hG := isProbabilityMeasure_contamination F H hε.1 (by linarith [hε.2])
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

/-- The lower bound for contaminated medians is attained: if `ε < 1/2` and `y` is at most the
quantile of `F` at level `(1/2 - ε) / (1 - ε)`, then that quantile is a median of
`(1 - ε) F + ε δ_y`. -/
theorem isMedian_contamination_dirac_quantile (F : Measure ℝ) [IsProbabilityMeasure F]
    (hε : ε < 1 / 2) (hy : y ≤ F.quantile ((1 / 2 - ε) / (1 - ε))) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y).IsMedian
      (F.quantile ((1 / 2 - ε) / (1 - ε))) := by
  have hε1 : 0 < 1 - ε := by linarith
  set a := (1 / 2 - ε) / (1 - ε)
  have ha' : a * (1 - ε) = 1 / 2 - ε := div_mul_cancel₀ _ hε1.ne'
  have ha0 : 0 < a := div_pos (by linarith) hε1
  have h1 := le_cdf_quantile F ((div_lt_one hε1).2 (by linarith) : a < 1)
  have h2 := measureReal_Iio_quantile_le F ha0
  have hd : (dirac y).real (Iic (F.quantile a)) = 1 := by simp [measureReal_def, hy]
  rw [cdf_eq_real] at h1
  rw [isMedian_iff, measureReal_contamination F _ (by linarith),
    measureReal_contamination F _ (by linarith), hd, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio]
  exact ⟨by nlinarith [le_max_left ε 0], by
    nlinarith [mul_nonneg (le_max_right ε 0)
      (measureReal_nonneg (μ := dirac y) (s := (Iio (F.quantile a))ᶜ))]⟩

/-- The upper bound for contaminated medians is attained: if `ε < 1/2` and `y` is at least the
upper quantile of `F` at level `1 / (2 (1 - ε))`, then that upper quantile is a median of
`(1 - ε) F + ε δ_y`. -/
theorem isMedian_contamination_dirac_upperQuantile (F : Measure ℝ) [IsProbabilityMeasure F]
    (hε : ε < 1 / 2) (hy : F.upperQuantile (1 / (2 * (1 - ε))) ≤ y) :
    (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • dirac y).IsMedian
      (F.upperQuantile (1 / (2 * (1 - ε)))) := by
  have hε1 : 0 < 2 * (1 - ε) := by linarith
  set b := 1 / (2 * (1 - ε))
  have hb' : b * (2 * (1 - ε)) = 1 := div_mul_cancel₀ _ hε1.ne'
  have h1 := le_cdf_upperQuantile F ((div_lt_one hε1).2 (by linarith) : b < 1)
  have h2 := measureReal_Iio_upperQuantile_le F (one_div_pos.2 hε1 : 0 < b)
  have hd : (dirac y).real (Ici (F.upperQuantile b)) = 1 := by simp [measureReal_def, hy]
  rw [cdf_eq_real] at h1
  rw [isMedian_iff, measureReal_contamination F _ (by linarith),
    measureReal_contamination F _ (by linarith), hd, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio]
  exact ⟨by
    nlinarith [mul_nonneg (le_max_right ε 0)
      (measureReal_nonneg (μ := dirac y) (s := Iic (F.upperQuantile b)))],
    by nlinarith [le_max_left ε 0]⟩

end MeasureTheory.Measure
