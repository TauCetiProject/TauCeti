/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Statistics.Nonparametric.CramerVonMises
public import TauCeti.Statistics.Nonparametric.Watson
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Explicit, order-statistic, pairwise, and Fourier formulas for Watson's statistic

This file develops the finite-sample identities for Watson's goodness-of-fit statistic
`MeasureTheory.Measure.watsonU2`. For a probability law `P` on `ℝ` with distribution function `F`
and a finite sample `x` of size `n`, expanding the variance of `G = F̂ₙ - F` gives the general
decomposition `watsonU2 P x = cvmStatistic P x - n (∫ G dP)²`. When `F` is continuous,
`∫ F dP = 1 / 2` and `∫ F̂ₙ dP = 1 - ū` with `ū = (∑ᵢ F(xᵢ)) / n`, yielding Watson's relation
`watsonU2 P x = cvmStatistic P x - n (ū - 1 / 2)²` and, for a sorted sample, the order-statistic
formula.

Combining that relation with the uniform Cramér–von Mises identity gives the pairwise
circular-distance formula `n / 12 - (2 n)⁻¹ ∑ᵢ ∑ⱼ |F(xᵢ) - F(xⱼ)| (1 - |F(xᵢ) - F(xⱼ)|)`.
Applying Parseval's identity on the unit circle `AddCircle 1` to the discrepancy `v ↦ F̂(v) - v`
yields the Fourier expansion
`watsonU2 P x = (2 π² n)⁻¹ ∑_{j ≥ 1} ‖∑ᵢ exp (2 π i j F(xᵢ))‖² / j²` together with its real
sine–cosine and pairwise cosine forms. Because `u ↦ exp (2 π i j u)` is a character of `ℝ / ℤ`,
the Fourier expansion makes rotation invariance modulo `1` and reflection invariance on `[0, 1]`
immediate.

## Main results

* `MeasureTheory.Measure.watsonU2_comp_equiv`, `MeasureTheory.Measure.watsonU2_map_add_const`,
  and `MeasureTheory.Measure.watsonU2_map_neg`: permutation invariance for any measure, translation
  invariance for any probability measure, and reflection invariance for continuous-CDF laws.
* `MeasureTheory.Measure.watsonU2_eq_cvmStatistic_sub_sq_integral` and
  `MeasureTheory.Measure.watsonU2_le_cvmStatistic`: the general variance–second-moment identity
  relating `watsonU2` and `TauCeti.cvmStatistic` for any probability law.
* `MeasureTheory.Measure.integral_cdf_eq_half`, `MeasureTheory.Measure.integral_empiricalCdf_eq`,
  and `MeasureTheory.Measure.integral_empiricalCdf_eq_one_sub_mean`: integrals of the population
  and empirical distribution functions.
* `MeasureTheory.Measure.watsonU2_eq_cvmStatistic_sub`: Watson's identity
  `watsonU2 P x = cvmStatistic P x - n (ū - 1 / 2)²` for continuous `cdf P`.
* `MeasureTheory.Measure.watsonU2_eq`: the order-statistic formula for a monotone sample.
* `MeasureTheory.Measure.watsonU2_volume_restrict_Icc`,
  `MeasureTheory.Measure.watsonU2_eq_pairwise`, and `MeasureTheory.Measure.watsonU2_of_unique`:
  the pairwise circular-distance formula and the single-observation value `1 / 12`.
* `MeasureTheory.Measure.hasSum_watsonU2_volume_restrict_Icc`,
  `MeasureTheory.Measure.hasSum_watsonU2`, `MeasureTheory.Measure.watsonU2_eq_tsum`,
  `MeasureTheory.Measure.watsonU2_eq_tsum_cos_sin`, and
  `MeasureTheory.Measure.watsonU2_eq_tsum_cos_sub`: the Fourier and trigonometric series
  representations of `watsonU2`.
* `MeasureTheory.Measure.watsonU2_volume_restrict_Icc_fract_add`,
  `MeasureTheory.Measure.watsonU2_volume_restrict_Icc_fract_cdf_add`, and
  `MeasureTheory.Measure.watsonU2_volume_restrict_Icc_one_sub`: rotation invariance modulo `1` and
  reflection invariance on `[0, 1]` (the latter for every sample in `ℝ`).

## References

* G. S. Watson, *Goodness-of-fit tests on a circle*, Biometrika 48 (1961), 109–114.
* E. García-Portugués and T. Verdebout, *An overview of uniformity tests on the hypersphere*,
  Section 2.2, arXiv:1804.00286.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

namespace MeasureTheory.Measure

open TauCeti

/-! ### Basic invariances and Cramér–von Mises decomposition -/

/-- Watson's statistic is invariant under reindexing the sample. -/
@[simp]
theorem watsonU2_comp_equiv (P : Measure ℝ) (e : κ' ≃ κ) (x : κ → ℝ) :
    watsonU2 P (x ∘ e) = watsonU2 P x := by
  simp only [watsonU2_def, Fintype.card_congr e, empiricalCdf_comp_equiv]

/-- Watson's statistic is invariant under translating a probability law and the sample together. -/
theorem watsonU2_map_add_const (P : Measure ℝ) [IsProbabilityMeasure P]
    (x : κ → ℝ) (a : ℝ) :
    watsonU2 (P.map (· + a)) (fun i ↦ x i + a) = watsonU2 P x := by
  have hmeas : Measurable (fun t : ℝ ↦ t + a) := measurable_id.add_const a
  have hmp : MeasurePreserving (fun t : ℝ ↦ t + a) P (P.map (· + a)) := ⟨hmeas, rfl⟩
  have : IsProbabilityMeasure (P.map (· + a)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hcdf (t : ℝ) : cdf (P.map (· + a)) (t + a) = cdf P t := by
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic]
    congr 1
    ext s
    simp only [mem_preimage, mem_Iic, add_le_add_iff_right]
  have hemp (t : ℝ) : empiricalCdf (fun i ↦ x i + a) (t + a) = empiricalCdf x t := by
    simp only [empiricalCdf_eq_card_filter_div, add_le_add_iff_right]
  rw [watsonU2_eq_card_mul_variance, watsonU2_eq_card_mul_variance,
    ← hmp.variance_fun_comp
      ((measurable_uncurry_empiricalCdf_sub_cdf _).of_uncurry_left
        (x := fun i ↦ x i + a)).aemeasurable]
  refine congrArg _ (variance_congr (.of_forall fun t ↦ ?_))
  simp only [Pi.sub_apply, hemp, hcdf]

/-- Watson's statistic is invariant under reflecting a continuous-CDF probability law and the
sample together. -/
theorem watsonU2_map_neg (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    watsonU2 (P.map Neg.neg) (fun i ↦ -x i) = watsonU2 P x := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have := (continuous_cdf_iff P).mp hP
  have hmp : MeasurePreserving Neg.neg P (P.map Neg.neg) := ⟨measurable_neg, rfl⟩
  have : IsProbabilityMeasure (P.map Neg.neg) :=
    ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hcdf (t : ℝ) : cdf (P.map Neg.neg) (-t) = 1 - cdf P t := by
    have hunion : {t} ∪ Ioi t = Ici t := by
      ext s
      simp only [mem_union, mem_singleton_iff, mem_Ioi, mem_Ici, le_iff_eq_or_lt, eq_comm]
    rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic,
      show Neg.neg ⁻¹' Iic (-t) = Ici t by ext s; simp, ← measureReal_Ioi_eq_one_sub_cdf,
      measureReal_def, measureReal_def, ← hunion,
      measure_union (disjoint_singleton_left.mpr (lt_irrefl t)) measurableSet_Ioi,
      measure_singleton, zero_add]
  have hne : ∀ᵐ t ∂P, ∀ i : κ, t ≠ x i := ae_all_iff.mpr fun i ↦ Measure.ae_ne P (x i)
  have hae : (fun t ↦ (empiricalCdf (fun i ↦ -x i) - ⇑(cdf (P.map Neg.neg))) (-t)) =ᵐ[P]
      -(empiricalCdf x - ⇑(cdf P)) := by
    filter_upwards [hne] with t ht
    have hfilt : (Finset.univ.filter fun i : κ ↦ -x i ≤ -t) =
        Finset.univ.filter fun i : κ ↦ ¬ x i ≤ t := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_le_neg_iff, not_le]
      exact ⟨fun h ↦ lt_of_le_of_ne h (ht i), fun h ↦ h.le⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
      (p := fun i : κ ↦ x i ≤ t)
    have hn : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hemp : empiricalCdf (fun i ↦ -x i) (-t) = 1 - empiricalCdf x t := by
      rw [empiricalCdf_eq_card_filter_div, empiricalCdf_eq_card_filter_div, hfilt]
      have hcast : ((Finset.univ.filter fun i : κ ↦ x i ≤ t).card : ℝ) +
          ((Finset.univ.filter fun i : κ ↦ ¬ x i ≤ t).card : ℝ) = Fintype.card κ := by
        exact_mod_cast hsum.trans Finset.card_univ
      field_simp
      linarith
    simp only [Pi.sub_apply, Pi.neg_apply, hemp, hcdf]
    ring
  rw [watsonU2_eq_card_mul_variance, watsonU2_eq_card_mul_variance,
    ← hmp.variance_fun_comp
      ((measurable_uncurry_empiricalCdf_sub_cdf _).of_uncurry_left
        (x := fun i ↦ -x i)).aemeasurable,
    variance_congr hae, variance_neg]

/-- For every probability law on `ℝ`, the CDF discrepancy is square-integrable. -/
private theorem memLp_empiricalCdf_sub_cdf (P : Measure ℝ) [IsProbabilityMeasure P]
    (x : κ → ℝ) :
    MemLp (empiricalCdf x - ⇑(cdf P)) 2 P := by
  refine MemLp.of_bound
    ((P.measurable_uncurry_empiricalCdf_sub_cdf.of_uncurry_left (x := x)).aestronglyMeasurable)
    1 (.of_forall fun t ↦ ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨by linarith [empiricalCdf_le_one x t, cdf_nonneg P t],
    by linarith [cdf_le_one P t, empiricalCdf_nonneg x t]⟩

/-- For any probability law on `ℝ`, Watson's statistic is the Cramér–von Mises statistic minus
`n` times the squared mean discrepancy. -/
theorem watsonU2_eq_cvmStatistic_sub_sq_integral (P : Measure ℝ) [IsProbabilityMeasure P]
    (x : κ → ℝ) :
    watsonU2 P x = cvmStatistic P x -
      Fintype.card κ * (∫ t, (empiricalCdf x t - cdf P t) ∂P) ^ 2 := by
  rw [watsonU2_eq_card_mul_variance, variance_eq_sub (memLp_empiricalCdf_sub_cdf P x), mul_sub,
    cvmStatistic_def]
  simp only [Pi.pow_apply, Pi.sub_apply]

/-- For every probability law on `ℝ`, Watson's statistic is at most the Cramér–von Mises
statistic. -/
theorem watsonU2_le_cvmStatistic (P : Measure ℝ) [IsProbabilityMeasure P] (x : κ → ℝ) :
    watsonU2 P x ≤ cvmStatistic P x := by
  rw [watsonU2_eq_cvmStatistic_sub_sq_integral]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- For a probability law with continuous CDF, the integral of the CDF against the law is `1 / 2`.
-/
theorem integral_cdf_eq_half (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) :
    ∫ t, cdf P t ∂P = 1 / 2 := by
  have := (continuous_cdf_iff P).mp hP
  calc ∫ t, cdf P t ∂P
      = ∫ v, v ∂(P.map (cdf P)) :=
        (integral_map (cdf P).mono.measurable.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ v in Icc (0 : ℝ) 1, v := by rw [cdf_map_eq_volume_restrict]
    _ = 1 / 2 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          integral_id]
        norm_num

/-- For a nonempty sample and any probability law `P` on `ℝ`, the integral of the empirical CDF
against `P` is `1` minus the sample average of the left-limit masses `P (-∞, xᵢ)`. -/
theorem integral_empiricalCdf_eq [Nonempty κ] (P : Measure ℝ) [IsProbabilityMeasure P]
    (x : κ → ℝ) :
    ∫ t, empiricalCdf x t ∂P = 1 - (∑ i, P.real (Iio (x i))) / Fintype.card κ := by
  have hn : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∀ t, (Fintype.card κ : ℝ) * empiricalCdf x t =
      ∑ i, (Ici (x i)).indicator (1 : ℝ → ℝ) t := fun t ↦ by
    rw [card_mul_empiricalCdf, Finset.natCast_card_filter]
    simp only [indicator_apply, mem_Ici, Pi.one_apply]
  have hint : ∀ i, Integrable ((Ici (x i)).indicator (1 : ℝ → ℝ)) P := fun i ↦
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hmul : (Fintype.card κ : ℝ) * ∫ t, empiricalCdf x t ∂P =
      ∑ i, (1 - P.real (Iio (x i))) := by
    rw [← integral_const_mul]
    simp_rw [hsum]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_one measurableSet_Ici, ← compl_Iio,
      measureReal_compl measurableSet_Iio, probReal_univ]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hmul
  exact (eq_div_iff_mul_eq hn).mpr (by rw [mul_comm, hmul]) |>.trans (by field_simp)

/-- For a nonempty sample whose observations carry no atomic mass under `P`, the integral of the
empirical CDF against `P` is `1` minus the average of `cdf P (x i)`. -/
theorem integral_empiricalCdf_eq_one_sub_mean [Nonempty κ] (P : Measure ℝ)
    [IsProbabilityMeasure P] {x : κ → ℝ} (hx : ∀ i, P {x i} = 0) :
    ∫ t, empiricalCdf x t ∂P = 1 - (∑ i, cdf P (x i)) / Fintype.card κ := by
  rw [integral_empiricalCdf_eq]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdisj : Disjoint (Iio (x i)) {x i} := disjoint_singleton_right.mpr (lt_irrefl _)
  rw [cdf_eq_real, measureReal_def, measureReal_def, ← Iio_union_right (a := x i),
    measure_union hdisj (measurableSet_singleton _), hx i, add_zero]

/-- **Watson's relation to the Cramér–von Mises statistic.** For a probability law with continuous
CDF `F`, `watsonU2 P x = cvmStatistic P x - n (ū - 1 / 2)²` where `ū` is the average of the
values `F (x i)`. -/
theorem watsonU2_eq_cvmStatistic_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    watsonU2 P x = cvmStatistic P x -
      Fintype.card κ * ((∑ i, cdf P (x i)) / Fintype.card κ - 1 / 2) ^ 2 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have := (continuous_cdf_iff P).mp hP
  have h1 : Integrable (empiricalCdf x) P :=
    Integrable.of_bound (monotone_empiricalCdf x).measurable.aestronglyMeasurable 1
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (empiricalCdf_nonneg x t)]
        exact empiricalCdf_le_one x t)
  have h2 : Integrable (fun t ↦ cdf P t) P :=
    Integrable.of_bound (cdf P).mono.measurable.aestronglyMeasurable 1
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg P t)]
        exact cdf_le_one P t)
  rw [watsonU2_eq_cvmStatistic_sub_sq_integral, integral_sub h1 h2,
    integral_empiricalCdf_eq_one_sub_mean P (fun i ↦ measure_singleton (x i)),
    integral_cdf_eq_half P hP]
  ring

/-! ### Order-statistic and pairwise circular-distance formulas -/

/-- **The order-statistic formula for Watson's statistic.** For a probability law with continuous
CDF `F` and a sorted sample `x 0 ≤ ⋯ ≤ x (n - 1)`,
`watsonU2 P x = 1 / (12 n) + ∑ᵢ (F(xᵢ) - (2 i + 1) / (2 n))² - n (ū - 1 / 2)²`. -/
theorem watsonU2_eq {n : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : Fin n → ℝ) (hx : Monotone x) :
    watsonU2 P x = 1 / (12 * n) +
      ∑ i : Fin n, (cdf P (x i) - (2 * i + 1) / (2 * n)) ^ 2 -
      n * ((∑ i, cdf P (x i)) / n - 1 / 2) ^ 2 := by
  rw [watsonU2_eq_cvmStatistic_sub P hP x, cvmStatistic_eq P hP x hx, Fintype.card_fin]

/-- Pure algebraic identity rewriting the Cramér–von Mises minus mean-shift expression into the
pairwise circular-distance sum. -/
private theorem cvm_sub_mean_eq_pairwise [Nonempty κ] (c : κ → ℝ) :
    (∑ i, c i ^ 2 + (Fintype.card κ : ℝ) / 3 -
        (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, max (c i) (c j)) -
      (Fintype.card κ : ℝ) * ((∑ i, c i) / Fintype.card κ - 1 / 2) ^ 2 =
      (Fintype.card κ : ℝ) / 12 -
        (2 * (Fintype.card κ : ℝ))⁻¹ * ∑ i, ∑ j, |c i - c j| * (1 - |c i - c j|) := by
  set n : ℝ := (Fintype.card κ : ℝ) with hn_def
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmax : ∑ i, ∑ j, max (c i) (c j) =
      n * ∑ i, c i + (1 / 2) * ∑ i, ∑ j, |c i - c j| := by
    have hpt (a b : ℝ) : max a b = a / 2 + b / 2 + |a - b| / 2 := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    simp only [← hn_def]
    ring
  have hsq : ∑ i, ∑ j, |c i - c j| ^ 2 =
      2 * n * ∑ i, c i ^ 2 - 2 * (∑ i, c i) ^ 2 := by
    have hexp (i j : κ) : |c i - c j| ^ 2 = c i ^ 2 + c j ^ 2 - 2 * (c i * c j) := by
      rw [sq_abs]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    simp only [← hn_def]
    ring
  have hpair : ∑ i, ∑ j, |c i - c j| * (1 - |c i - c j|) =
      (∑ i, ∑ j, |c i - c j|) - ∑ i, ∑ j, |c i - c j| ^ 2 := by
    simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
  rw [hmax, hpair, hsq]
  field_simp
  ring

/-- **Pairwise circular-distance formula for the uniform law.** For a sample `c` in `[0, 1]` of
size `n`, `watsonU2 U c = n / 12 - (2 n)⁻¹ ∑ᵢ ∑ⱼ |c i - c j| (1 - |c i - c j|)`. -/
theorem watsonU2_volume_restrict_Icc (c : κ → ℝ) (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) :
    watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) c =
      (Fintype.card κ : ℝ) / 12 -
        (2 * (Fintype.card κ : ℝ))⁻¹ * ∑ i, ∑ j, |c i - c j| * (1 - |c i - c j|) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hU : Continuous (cdf (volume.restrict (Icc (0 : ℝ) 1))) := continuous_cdf_of_noAtoms _
  rw [watsonU2_eq_cvmStatistic_sub _ hU c, cvmStatistic_volume_restrict_Icc c hc]
  have hcdf : ∀ i, cdf (volume.restrict (Icc (0 : ℝ) 1)) (c i) = c i := fun i ↦
    Probability.cdf_volume_restrict_Icc_zero_one (hc i)
  simp_rw [hcdf]
  exact cvm_sub_mean_eq_pairwise c

/-- **Pairwise circular-distance formula for Watson's statistic.** For a probability law with
continuous CDF `F`, `watsonU2 P x = n / 12 - (2 n)⁻¹ ∑ᵢ ∑ⱼ |F(xᵢ) - F(xⱼ)| (1 - |F(xᵢ) - F(xⱼ)|)`.
-/
theorem watsonU2_eq_pairwise (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    watsonU2 P x = (Fintype.card κ : ℝ) / 12 -
      (2 * (Fintype.card κ : ℝ))⁻¹ * ∑ i, ∑ j,
        |cdf P (x i) - cdf P (x j)| * (1 - |cdf P (x i) - cdf P (x j)|) := by
  rw [watsonU2_eq_watsonU2_cdf_comp P hP x,
    watsonU2_volume_restrict_Icc _ fun i ↦ ⟨cdf_nonneg P (x i), cdf_le_one P (x i)⟩]

/-- For a single observation and any probability law with continuous CDF, Watson's statistic is
`1 / 12`. -/
theorem watsonU2_of_unique [Unique κ] (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    watsonU2 P x = 1 / 12 := by
  rw [watsonU2_eq_pairwise P hP x]
  simp

/-! ### Fourier and trigonometric formulas -/

/-- The `k`-th Fourier coefficient on `[0, 1]` of the step indicator `1_{[u, ∞)}` for `u ∈ [0, 1]`
and `k ≠ 0`. -/
private theorem fourierCoeffOn_indicator_Ici {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {k : ℤ} (hk : k ≠ 0) :
    AddCircle.fourierCoeffOn zero_lt_one ((Ici u).indicator (1 : ℝ → ℂ)) k =
      (1 - Complex.exp (-2 * Real.pi * Complex.I * k * u)) /
        (-2 * Real.pi * Complex.I * k) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hs : Icc (0 : ℝ) 1 ∩ Ici u = Icc u 1 := by
    ext v
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun ⟨⟨_, hv1⟩, huv⟩ ↦ ⟨huv, hv1⟩, fun ⟨huv, hv1⟩ ↦ ⟨⟨hu.left.trans huv, hv1⟩, huv⟩⟩
  have hind (v : ℝ) :
      AddCircle.fourier (-k) (v : AddCircle (1 : ℝ)) • (Ici u).indicator (1 : ℝ → ℂ) v =
        (Ici u).indicator (fun w : ℝ ↦ AddCircle.fourier (-k) (w : AddCircle (1 : ℝ))) v := by
    by_cases hv : v ∈ Ici u <;> simp [hv]
  have hcont : Continuous (fun w : ℝ ↦ AddCircle.fourier (-k) (w : AddCircle (1 : ℝ))) :=
    (AddCircle.fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  have h1 : (((1 : ℝ) : AddCircle (1 : ℝ))) = 0 := by
    simpa only [zero_add, QuotientAddGroup.mk_zero] using AddCircle.coe_add_period (1 : ℝ) (0 : ℝ)
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  simp_rw [hind]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ici, hs, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu.right,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ ↦ AddCircle.hasDerivAt_div_mul_fourier_neg ⟨zero_lt_one⟩ hk w)
      (hcont.intervalIntegrable _ _)]
  simp only [ofReal_one, h1, AddCircle.fourier_eval_zero, mul_one,
    AddCircle.fourier_coe_apply, div_one, Int.cast_neg]
  have hexp : 2 * ↑Real.pi * I * -(k : ℂ) * ↑u = -2 * ↑Real.pi * I * ↑k * ↑u := by ring
  rw [hexp]
  ring

/-- The `k`-th Fourier coefficient on `[0, 1]` of the identity function `v ↦ v` for `k ≠ 0`. -/
private theorem fourierCoeffOn_ofReal_id {k : ℤ} (hk : k ≠ 0) :
    AddCircle.fourierCoeffOn zero_lt_one (fun v : ℝ ↦ (v : ℂ)) k =
      1 / (-2 * Real.pi * Complex.I * k) := by
  have hconst : AddCircle.fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ (1 : ℂ)) k = 0 := by
    have h0 := fourierCoeffOn_indicator_Ici (u := 0) ⟨le_rfl, zero_le_one⟩ hk
    have hae : (Ici (0 : ℝ)).indicator (1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      simp [hv.left.le]
    rw [← AddCircle.fourierCoeffOn_congr_ae zero_lt_one hae, h0]
    simp
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 x := fun x _ ↦ by
    have h := (hasDerivAt_id x).smul_const (1 : ℂ)
    simpa only [id_eq, Complex.real_smul, mul_one, one_smul] using h
  rw [AddCircle.fourierCoeffOn_of_hasDerivAt zero_lt_one hk hderiv intervalIntegrable_const,
    hconst]
  simp

/-- Interval integrability on `[0, 1]` of a Fourier character times a step indicator. -/
private theorem intervalIntegrable_fourier_smul_indicator_Ici (u : ℝ) (k : ℤ) :
    IntervalIntegrable (fun v : ℝ ↦
      AddCircle.fourier (-k) (v : AddCircle (1 : ℝ)) •
        (Ici u).indicator (1 : ℝ → ℂ) v) volume 0 1 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hcont : Continuous (fun v : ℝ ↦ AddCircle.fourier (-k) (v : AddCircle (1 : ℝ))) :=
    (AddCircle.fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  have hmeas : Measurable ((Ici u).indicator (1 : ℝ → ℂ)) :=
    measurable_const.indicator measurableSet_Ici
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  refine Integrable.of_bound (hcont.measurable.smul hmeas).aestronglyMeasurable 1
    (.of_forall fun v ↦ ?_)
  have hfn : ‖AddCircle.fourier (-k) (v : AddCircle (1 : ℝ))‖ = 1 := by
    rw [AddCircle.fourier_coe_apply]
    simp [Complex.norm_exp]
  rw [norm_smul, hfn, one_mul]
  by_cases hv : v ∈ Ici u <;> simp [hv]

/-- Pointwise complex decomposition of the empirical-CDF discrepancy as an average of centered
step indicators. -/
private theorem ofReal_empiricalCdf_sub_eq [Nonempty κ] (c : κ → ℝ) (v : ℝ) :
    ((empiricalCdf c v - v : ℝ) : ℂ) =
      (Fintype.card κ : ℂ)⁻¹ * ∑ i, ((Ici (c i)).indicator (1 : ℝ → ℂ) v - (v : ℂ)) := by
  have hn : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hreal : (Fintype.card κ : ℝ) * (empiricalCdf c v - v) =
      ∑ i, ((Ici (c i)).indicator (1 : ℝ → ℝ) v - v) := by
    rw [mul_sub, card_mul_empiricalCdf, Finset.natCast_card_filter, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [indicator_apply, mem_Ici, Pi.one_apply]
  have hcast : (Fintype.card κ : ℂ) * ((empiricalCdf c v - v : ℝ) : ℂ) =
      ∑ i, (Complex.ofReal ((Ici (c i)).indicator (1 : ℝ → ℝ) v) - (v : ℂ)) := by
    exact_mod_cast hreal
  have hmul : (Fintype.card κ : ℂ) * ((empiricalCdf c v - v : ℝ) : ℂ) =
      ∑ i, ((Ici (c i)).indicator (1 : ℝ → ℂ) v - (v : ℂ)) :=
    hcast.trans (Finset.sum_congr rfl fun i _ ↦ by by_cases hv : v ∈ Ici (c i) <;> simp [hv])
  exact ((inv_mul_eq_iff_eq_mul₀ hn).mpr hmul.symm).symm

/-- For a nonempty sample `c` in `[0, 1]` and `k ≠ 0`, the `k`-th Fourier coefficient on `[0, 1]`
of the discrepancy `v ↦ empiricalCdf c v - v`. -/
private theorem fourierCoeffOn_empiricalCdf_sub [Nonempty κ] (c : κ → ℝ)
    (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) {k : ℤ} (hk : k ≠ 0) :
    AddCircle.fourierCoeffOn zero_lt_one (fun v : ℝ ↦ ((empiricalCdf c v - v : ℝ) : ℂ)) k =
      (2 * Real.pi * Complex.I * k * Fintype.card κ)⁻¹ *
        ∑ i, Complex.exp (-2 * Real.pi * Complex.I * k * (c i : ℂ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hcont : Continuous (fun v : ℝ ↦ AddCircle.fourier (-k) (v : AddCircle (1 : ℝ))) :=
    (AddCircle.fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  have hint_id : IntervalIntegrable (fun v : ℝ ↦
      AddCircle.fourier (-k) (v : AddCircle (1 : ℝ)) • (v : ℂ)) volume 0 1 :=
    (hcont.smul Complex.continuous_ofReal).intervalIntegrable 0 1
  have hpt (v : ℝ) : AddCircle.fourier (-k) (v : AddCircle (1 : ℝ)) •
      ((empiricalCdf c v - v : ℝ) : ℂ) =
      (Fintype.card κ : ℂ)⁻¹ * ∑ i,
        (AddCircle.fourier (-k) (v : AddCircle (1 : ℝ)) •
            (Ici (c i)).indicator (1 : ℝ → ℂ) v -
          AddCircle.fourier (-k) (v : AddCircle (1 : ℝ)) • (v : ℂ)) := by
    rw [smul_eq_mul, ofReal_empiricalCdf_sub_eq c v, mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_eq_mul, mul_sub]
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ ↦
      (intervalIntegrable_fourier_smul_indicator_Ici (c i) k).sub hint_id]
  have hterm (i : κ) :
      ∫ v in (0 : ℝ)..1,
        (AddCircle.fourier (-k) (v : AddCircle (1 : ℝ)) •
            (Ici (c i)).indicator (1 : ℝ → ℂ) v -
          AddCircle.fourier (-k) (v : AddCircle (1 : ℝ)) • (v : ℂ)) =
        (2 * Real.pi * Complex.I * k)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * k * (c i : ℂ)) := by
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_fourier_smul_indicator_Ici (c i) k) hint_id]
    have h1 := fourierCoeffOn_indicator_Ici (hc i) hk
    have h2 := fourierCoeffOn_ofReal_id hk
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul] at h1 h2
    rw [h1, h2]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- For a nonempty sample `c` in `[0, 1]` and `k ≠ 0`, the squared norm of the `k`-th Fourier
coefficient of `v ↦ empiricalCdf c v - v` expressed via `exp (2 π i k c i)`. -/
private theorem norm_sq_fourierCoeffOn_empiricalCdf_sub [Nonempty κ] (c : κ → ℝ)
    (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) {k : ℤ} (hk : k ≠ 0) :
    ‖AddCircle.fourierCoeffOn zero_lt_one (fun v : ℝ ↦ ((empiricalCdf c v - v : ℝ) : ℂ)) k‖ ^ 2 =
      (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (Fintype.card κ : ℝ) ^ 2)⁻¹ *
        ‖∑ i, Complex.exp (2 * Real.pi * Complex.I * k * (c i : ℂ))‖ ^ 2 := by
  rw [fourierCoeffOn_empiricalCdf_sub c hc hk, norm_mul, mul_pow, norm_inv]
  have hconj : ∑ i, Complex.exp (-2 * Real.pi * Complex.I * k * (c i : ℂ)) =
      starRingEnd ℂ (∑ i, Complex.exp (2 * Real.pi * Complex.I * k * (c i : ℂ))) := by
    rw [_root_.map_sum (starRingEnd ℂ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  rw [hconj, RCLike.norm_conj]
  have hnorm : ‖(2 : ℂ) * Real.pi * Complex.I * k * Fintype.card κ‖ ^ 2 =
      4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (Fintype.card κ : ℝ) ^ 2 := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_natCast, mul_pow, sq_abs]
    ring
  rw [inv_pow, hnorm]

/-- Splitting a symmetric `ℤ`-indexed `HasSum` into twice the sum over positive integers. -/
private theorem hasSum_nat_of_hasSum_int_even {a : ℤ → ℝ} {S : ℝ}
    (hS : HasSum a S) (heven : ∀ k : ℤ, a (-k) = a k) :
    HasSum (fun j : ℕ ↦ 2 * a ((j + 1 : ℕ) : ℤ)) (S - a 0) := by
  have hb : HasSum (fun k : ℤ ↦ if k = 0 then 0 else a k) (S - a 0) := by
    refine (hS.sub (hasSum_ite_eq 0 (a 0))).congr_fun fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk]
  have hpos_inj : Function.Injective (fun j : ℕ ↦ ((j + 1 : ℕ) : ℤ)) := fun i j h ↦ by
    dsimp at h; omega
  have hneg_inj : Function.Injective (fun j : ℕ ↦ -((j + 1 : ℕ) : ℤ)) := fun i j h ↦ by
    dsimp at h; omega
  have hsum_nat : Summable (fun j : ℕ ↦ a ((j + 1 : ℕ) : ℤ)) := by
    refine (hb.summable.comp_injective hpos_inj).congr fun j ↦ ?_
    simp only [Function.comp_apply, Nat.cast_eq_zero, Nat.add_one_ne_zero, ↓reduceIte]
  set T : ℝ := ∑' j : ℕ, a ((j + 1 : ℕ) : ℤ)
  have hT : HasSum (fun j : ℕ ↦ a ((j + 1 : ℕ) : ℤ)) T := hsum_nat.hasSum
  have hpos : HasSum (fun k : ℤ ↦ if 0 < k then a k else 0) T := by
    refine (hpos_inj.hasSum_iff (f := fun k : ℤ ↦ if 0 < k then a k else 0) ?_).mp ?_
    · intro k hk
      split_ifs with h
      · exact absurd ⟨(k - 1).toNat, by dsimp; omega⟩ hk
      · rfl
    · refine hT.congr_fun fun j ↦ ?_
      simp [Function.comp_apply]
  have hneg : HasSum (fun k : ℤ ↦ if k < 0 then a k else 0) T := by
    refine (hneg_inj.hasSum_iff (f := fun k : ℤ ↦ if k < 0 then a k else 0) ?_).mp ?_
    · intro k hk
      split_ifs with h
      · exact absurd ⟨(-k - 1).toNat, by dsimp; omega⟩ hk
      · rfl
    · refine hT.congr_fun fun j ↦ ?_
      have hlt : -((j + 1 : ℕ) : ℤ) < 0 := by omega
      simp only [Function.comp_apply, hlt, ↓reduceIte, heven]
  have hsplit : (fun k : ℤ ↦ if k = 0 then 0 else a k) =
      fun k ↦ (if 0 < k then a k else 0) + (if k < 0 then a k else 0) := by
    ext k
    rcases lt_trichotomy k 0 with h | rfl | h
    · simp [h.ne, h, not_lt.mpr h.le]
    · simp
    · simp [h.ne', h, not_lt.mpr h.le]
  rw [← show 2 * T = S - a 0 by rw [two_mul]; exact (hpos.add hneg).unique (hsplit ▸ hb)]
  exact hT.mul_left 2

/-- The `L²` energy minus the squared zeroth Fourier coefficient of `v ↦ empiricalCdf c v - v`
on `[0, 1]` equals the variance of the discrepancy under the uniform law on `[0, 1]`. -/
private theorem parseval_sub_zero_eq_variance (c : κ → ℝ) :
    (1 - 0 : ℝ)⁻¹ • (∫ v in (0 : ℝ)..1, ‖((empiricalCdf c v - v : ℝ) : ℂ)‖ ^ 2) -
        ‖AddCircle.fourierCoeffOn zero_lt_one
          (fun v : ℝ ↦ ((empiricalCdf c v - v : ℝ) : ℂ)) 0‖ ^ 2 =
      Var[empiricalCdf c - ⇑(cdf (volume.restrict (Icc (0 : ℝ) 1)));
        volume.restrict (Icc (0 : ℝ) 1)] := by
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have h0 : ‖AddCircle.fourierCoeffOn zero_lt_one
      (fun v : ℝ ↦ ((empiricalCdf c v - v : ℝ) : ℂ)) 0‖ ^ 2 =
      (∫ v, (empiricalCdf c v - cdf U v) ∂U) ^ 2 := by
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
    simp only [neg_zero, AddCircle.fourier_zero, smul_eq_mul, one_mul]
    rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    congr 1
    refine setIntegral_congr_ae measurableSet_Icc (.of_forall fun v hv ↦ ?_)
    rw [show U = volume.restrict (Icc (0 : ℝ) 1) from rfl,
      Probability.cdf_volume_restrict_Icc_zero_one hv]
  have h2 : (1 - 0 : ℝ)⁻¹ • (∫ v in (0 : ℝ)..1, ‖((empiricalCdf c v - v : ℝ) : ℂ)‖ ^ 2) =
      ∫ v, (empiricalCdf c v - cdf U v) ^ 2 ∂U := by
    rw [sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Icc (.of_forall fun v hv ↦ ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, U,
      Probability.cdf_volume_restrict_Icc_zero_one hv]
  rw [h0, h2, variance_eq_sub (memLp_empiricalCdf_sub_cdf U c)]
  simp only [Pi.pow_apply, Pi.sub_apply]

/-- For a real-valued function on `[0, 1]`, the squared norms of its `k`-th and `(-k)`-th Fourier
coefficients agree. -/
private theorem norm_sq_fourierCoeffOn_ofReal_neg (g : ℝ → ℝ) (k : ℤ) :
    ‖AddCircle.fourierCoeffOn zero_lt_one (fun v : ℝ ↦ (g v : ℂ)) (-k)‖ ^ 2 =
      ‖AddCircle.fourierCoeffOn zero_lt_one (fun v : ℝ ↦ (g v : ℂ)) k‖ ^ 2 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hconj : AddCircle.fourierCoeffOn zero_lt_one (fun v : ℝ ↦ (g v : ℂ)) (-k) =
      starRingEnd ℂ (AddCircle.fourierCoeffOn zero_lt_one (fun v : ℝ ↦ (g v : ℂ)) k) := by
    rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral, sub_zero,
      div_one, one_smul, one_smul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
    refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun v _ ↦ ?_)
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, AddCircle.fourier_coe_apply,
      ← Complex.exp_conj]
    congr 2
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, Int.cast_neg]
    ring
  rw [hconj, RCLike.norm_conj]

/-- **Parseval series for Watson's statistic under the uniform law.** For a sample `c` in `[0, 1]`
of size `n`, the scaled squared trigonometric sums converge to `watsonU2 U c`. -/
theorem hasSum_watsonU2_volume_restrict_Icc (c : κ → ℝ) (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun j : ℕ ↦ (2 * Real.pi ^ 2 * Fintype.card κ)⁻¹ *
        (‖∑ i, Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * (c i : ℂ))‖ ^ 2 /
          ((j : ℝ) + 1) ^ 2))
      (watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) c) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [hasSum_zero]
  set f : ℝ → ℂ := fun v ↦ ((empiricalCdf c v - v : ℝ) : ℂ)
  have hL2 : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound
      (Complex.continuous_ofReal.measurable.comp
        ((monotone_empiricalCdf c).measurable.sub measurable_id)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨by linarith [empiricalCdf_le_one c v, hv.left],
      by linarith [hv.right, empiricalCdf_nonneg c v]⟩
  have hsub := hasSum_nat_of_hasSum_int_even (AddCircle.hasSum_sq_fourierCoeffOn zero_lt_one hL2)
    (fun k ↦ norm_sq_fourierCoeffOn_ofReal_neg (fun v ↦ empiricalCdf c v - v) k)
  rw [parseval_sub_zero_eq_variance c] at hsub
  have hscaled := hsub.mul_left (Fintype.card κ : ℝ)
  rw [← watsonU2_eq_card_mul_variance] at hscaled
  refine hscaled.congr_fun fun j ↦ ?_
  have hj : ((j + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have hn : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [norm_sq_fourierCoeffOn_empiricalCdf_sub c hc hj]
  push_cast
  field_simp
  ring

/-- **Parseval series for Watson's statistic.** For a probability law with continuous CDF `F`,
the Fourier terms converge to `watsonU2 P x`. -/
theorem hasSum_watsonU2 (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    HasSum
      (fun j : ℕ ↦ (2 * Real.pi ^ 2 * Fintype.card κ)⁻¹ *
        (‖∑ i, Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) *
          (cdf P (x i) : ℂ))‖ ^ 2 / ((j : ℝ) + 1) ^ 2))
      (watsonU2 P x) := by
  rw [watsonU2_eq_watsonU2_cdf_comp P hP x]
  exact hasSum_watsonU2_volume_restrict_Icc _ fun i ↦ ⟨cdf_nonneg P (x i), cdf_le_one P (x i)⟩

/-- **Fourier form of Watson's statistic** for a sample in `[0, 1]` under the uniform law. -/
theorem watsonU2_volume_restrict_Icc_eq_tsum (c : κ → ℝ) (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) :
    watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) c = (2 * Real.pi ^ 2 * Fintype.card κ)⁻¹ *
      ∑' j : ℕ, ‖∑ i, Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * (c i : ℂ))‖ ^ 2 /
        ((j : ℝ) + 1) ^ 2 := by
  rw [← (hasSum_watsonU2_volume_restrict_Icc c hc).tsum_eq, tsum_mul_left]

/-- **Fourier form of Watson's statistic.** For a probability law with continuous CDF `F`,
`watsonU2 P x = (2 π² n)⁻¹ ∑_{j ≥ 1} ‖∑ᵢ exp (2 π i j F(xᵢ))‖² / j²`. -/
theorem watsonU2_eq_tsum (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    watsonU2 P x = (2 * Real.pi ^ 2 * Fintype.card κ)⁻¹ * ∑' j : ℕ,
      ‖∑ i, Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * (cdf P (x i) : ℂ))‖ ^ 2 /
        ((j : ℝ) + 1) ^ 2 := by
  rw [← (hasSum_watsonU2 P hP x).tsum_eq, tsum_mul_left]

/-- Squared modulus of a sum of unit-circle exponentials in sine–cosine form. -/
private theorem norm_sum_exp_mul_I_sq (θ : κ → ℝ) :
    ‖∑ i, Complex.exp ((θ i : ℂ) * Complex.I)‖ ^ 2 =
      (∑ i, Real.cos (θ i)) ^ 2 + (∑ i, Real.sin (θ i)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  simp only [Complex.re_sum, Complex.im_sum, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **Sine–cosine Fourier form of Watson's statistic.** For a probability law with continuous
CDF `F`, `watsonU2 P x` expands as the weighted sum of squared cosine and sine sample sums. -/
theorem watsonU2_eq_tsum_cos_sin (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    watsonU2 P x = (2 * Real.pi ^ 2 * Fintype.card κ)⁻¹ * ∑' j : ℕ,
      ((∑ i, Real.cos (2 * Real.pi * ((j : ℝ) + 1) * cdf P (x i))) ^ 2 +
        (∑ i, Real.sin (2 * Real.pi * ((j : ℝ) + 1) * cdf P (x i))) ^ 2) /
        ((j : ℝ) + 1) ^ 2 := by
  rw [watsonU2_eq_tsum P hP x]
  congr 1
  refine tsum_congr fun j ↦ ?_
  congr 1
  have harg (i : κ) : 2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * (cdf P (x i) : ℂ) =
      ((2 * Real.pi * ((j : ℝ) + 1) * cdf P (x i) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  simp_rw [harg]
  exact norm_sum_exp_mul_I_sq _

/-- **Pairwise cosine Fourier form of Watson's statistic.** For a probability law with continuous
CDF `F`, `watsonU2 P x = (2 π² n)⁻¹ ∑_{j ≥ 1} (∑ᵢ ∑ₗ cos (2 π j (F(xᵢ) - F(xₗ)))) / j²`. -/
theorem watsonU2_eq_tsum_cos_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    watsonU2 P x = (2 * Real.pi ^ 2 * Fintype.card κ)⁻¹ * ∑' j : ℕ,
      (∑ i, ∑ l, Real.cos (2 * Real.pi * ((j : ℝ) + 1) * (cdf P (x i) - cdf P (x l)))) /
        ((j : ℝ) + 1) ^ 2 := by
  rw [watsonU2_eq_tsum_cos_sin P hP x]
  congr 1
  refine tsum_congr fun j ↦ ?_
  congr 1
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Real.cos_sub]
  congr 1
  ring

/-! ### Rotation and reflection invariance on the circle `[0, 1]` -/

/-- **Rotation invariance modulo `1`.** Shifting a sample in `[0, 1]` by any real number `a`
modulo `1` leaves Watson's statistic for the uniform law unchanged. -/
theorem watsonU2_volume_restrict_Icc_fract_add (c : κ → ℝ) (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1)
    (a : ℝ) :
    watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ Int.fract (c i + a)) =
      watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) c := by
  have hfr (i : κ) : Int.fract (c i + a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [watsonU2_volume_restrict_Icc_eq_tsum _ hfr, watsonU2_volume_restrict_Icc_eq_tsum c hc]
  congr 1
  refine tsum_congr fun j ↦ ?_
  congr 2
  have hterm (i : κ) :
      Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) *
          ((Int.fract (c i + a) : ℝ) : ℂ)) =
        Complex.exp (((2 * Real.pi * ((j + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * (c i : ℂ)) := by
    rw [Int.fract, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_intCast,
      ← Complex.exp_add]
    have hper : Complex.exp ((((j + 1 : ℕ) * (-⌊c i + a⌋) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) =
        1 := Complex.exp_int_mul_two_pi_mul_I _
    calc Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) *
            ((c i : ℂ) + (a : ℂ) - (⌊c i + a⌋ : ℂ)))
        = Complex.exp ((((2 * Real.pi * ((j + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) * Complex.I +
            2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * (c i : ℂ)) +
            (((j + 1 : ℕ) * (-⌊c i + a⌋) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
          congr 1
          push_cast
          ring
      _ = Complex.exp (((2 * Real.pi * ((j + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) * Complex.I +
            2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) * (c i : ℂ)) := by
          rw [Complex.exp_add, hper, mul_one]
  simp_rw [hterm, ← Finset.mul_sum, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Rotating the probability-integral-transformed sample `F ∘ x` modulo `1` preserves Watson's
statistic for any probability law with continuous CDF `F`. -/
theorem watsonU2_volume_restrict_Icc_fract_cdf_add (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) (a : ℝ) :
    watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ Int.fract (cdf P (x i) + a)) =
      watsonU2 P x := by
  rw [watsonU2_volume_restrict_Icc_fract_add _ (fun i ↦ ⟨cdf_nonneg P (x i), cdf_le_one P (x i)⟩),
    ← watsonU2_eq_watsonU2_cdf_comp P hP x]

/-- **Reflection invariance on `[0, 1]`.** Replacing any real sample `c` by `1 - c` leaves
Watson's statistic for the uniform law on `[0, 1]` unchanged. -/
theorem watsonU2_volume_restrict_Icc_one_sub (c : κ → ℝ) :
    watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ 1 - c i) =
      watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) c := by
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hU : Continuous (cdf U) := continuous_cdf_of_noAtoms U
  have hUneg : IsProbabilityMeasure (U.map Neg.neg) :=
    ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmap : (U.map Neg.neg).map (· + 1) = U := by
    rw [Measure.map_map (measurable_add_const (1 : ℝ)) measurable_neg]
    have hpre : (fun t : ℝ ↦ -t + 1) ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
      ext t
      simp only [mem_preimage, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h2], by linarith [h1]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith [h2], by linarith [h1]⟩⟩
    have hvol : volume.map (fun t : ℝ ↦ -t + 1) = volume := by
      rw [show (fun t : ℝ ↦ -t + 1) = (· + 1) ∘ Neg.neg from rfl,
        ← Measure.map_map (measurable_add_const (1 : ℝ)) measurable_neg,
        Measure.map_neg_eq_self, (measurePreserving_add_right volume (1 : ℝ)).map_eq]
    have hcomp : ((· + (1 : ℝ)) ∘ Neg.neg) = fun t : ℝ ↦ -t + 1 := rfl
    rw [hcomp, show U = volume.restrict (Icc (0 : ℝ) 1) from rfl]
    nth_rw 1 [← hpre]
    rw [← Measure.restrict_map (measurable_neg.add_const 1) measurableSet_Icc, hvol]
  have hsub : (fun i ↦ 1 - c i) = (fun i ↦ -c i + 1) := funext fun _ ↦ by ring
  nth_rw 1 [hsub, ← hmap]
  rw [watsonU2_map_add_const (U.map Neg.neg) (fun i ↦ -c i) 1, watsonU2_map_neg U hU c]

/-! ### Sharpness examples -/

/-- Continuity of `cdf P` is necessary in `watsonU2_eq_cvmStatistic_sub`: for `P = Measure.dirac 0`
and `x = ![0]`, both `watsonU2` and `cvmStatistic` vanish, whereas the continuous-CDF right-hand
side evaluates to `-1 / 4`. -/
example :
    watsonU2 (Measure.dirac (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 ∧
      cvmStatistic (Measure.dirac (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) -
        (Fintype.card (Fin 1) : ℝ) *
          ((∑ i : Fin 1, cdf (Measure.dirac (0 : ℝ)) ((fun _ : Fin 1 ↦ (0 : ℝ)) i)) /
            Fintype.card (Fin 1) - 1 / 2) ^ 2 = -1 / 4 := by
  have hcdf : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  have hemp : empiricalCdf (fun _ : Fin 1 ↦ (0 : ℝ)) 0 = 1 :=
    empiricalCdf_eq_one_iff.mpr fun _ ↦ le_rfl
  constructor
  · rw [watsonU2_def]
    simp [hcdf, hemp]
  · rw [cvmStatistic_def]
    simp [hcdf, hemp]
    norm_num

/-- Monotonicity of `x` is necessary in the order-statistic formula `watsonU2_eq`: for the
uniform law on `[0, 1]` and the unsorted sample `![1, 0]`, `watsonU2` is `1 / 6`, while the
order-statistic right-hand side evaluates to `7 / 6`. -/
example :
    watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) (![1, 0] : Fin 2 → ℝ) = 1 / 6 ∧
      1 / (12 * (2 : ℝ)) +
        ∑ i : Fin 2, (cdf (volume.restrict (Icc (0 : ℝ) 1)) (![1, 0] i) -
          (2 * (i : ℝ) + 1) / (2 * 2)) ^ 2 -
        2 * ((∑ i : Fin 2, cdf (volume.restrict (Icc (0 : ℝ) 1)) (![1, 0] i)) / 2 -
          1 / 2) ^ 2 = 7 / 6 := by
  have hc : ∀ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> simp
  have h0 : cdf (volume.restrict (Icc (0 : ℝ) 1)) 0 = 0 :=
    Probability.cdf_volume_restrict_Icc_zero_one ⟨le_rfl, zero_le_one⟩
  have h1 : cdf (volume.restrict (Icc (0 : ℝ) 1)) 1 = 1 :=
    Probability.cdf_volume_restrict_Icc_zero_one ⟨zero_le_one, le_rfl⟩
  constructor
  · rw [watsonU2_volume_restrict_Icc _ hc]
    simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two, h0, h1]
    norm_num

/-- Membership in `[0, 1]` is necessary in `watsonU2_volume_restrict_Icc_fract_add`: for
`c = ![1 / 2, 3 / 2]`, `Int.fract (c i + 0) = ![1 / 2, 1 / 2]` has Watson statistic `1 / 6`,
whereas `c` itself has Watson statistic `1 / 24`. -/
example :
    watsonU2 (volume.restrict (Icc (0 : ℝ) 1)) (![1 / 2, 3 / 2] : Fin 2 → ℝ) = 1 / 24 ∧
      watsonU2 (volume.restrict (Icc (0 : ℝ) 1))
        (fun i : Fin 2 ↦ Int.fract ((![1 / 2, 3 / 2] : Fin 2 → ℝ) i + 0)) = 1 / 6 := by
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hfr : (fun i : Fin 2 ↦ Int.fract ((![1 / 2, 3 / 2] : Fin 2 → ℝ) i + 0)) =
      ![1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> norm_num [Int.fract]
  have hfr_mem : ∀ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> norm_num
  have h16 : watsonU2 U (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 1 / 6 := by
    rw [watsonU2_volume_restrict_Icc _ hfr_mem]
    simp [Fin.sum_univ_two]
    norm_num
  have hcomp : watsonU2 U (![1 / 2, 3 / 2] : Fin 2 → ℝ) =
      watsonU2 U (![1 / 2, 1] : Fin 2 → ℝ) := by
    rw [watsonU2_eq_card_mul_variance, watsonU2_eq_card_mul_variance]
    refine congrArg _ (variance_congr ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ne U 1] with v hv hv1
    have hvlt : v < 1 := lt_of_le_of_ne hv.right hv1
    have hle1 : ¬ (3 / 2 : ℝ) ≤ v := by linarith
    have hle2 : ¬ (1 : ℝ) ≤ v := by linarith
    have hcard : (Finset.univ.filter fun i : Fin 2 ↦ (![1 / 2, 3 / 2] : Fin 2 → ℝ) i ≤ v).card =
        (Finset.univ.filter fun i : Fin 2 ↦ (![1 / 2, 1] : Fin 2 → ℝ) i ≤ v).card := by
      congr 1
      ext i
      fin_cases i <;> simp [hle1, hle2]
    simp only [Pi.sub_apply, empiricalCdf_eq_card_filter_div, hcard]
  have h12_mem : ∀ i : Fin 2, (![1 / 2, 1] : Fin 2 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> norm_num
  refine ⟨?_, by rw [hfr, h16]⟩
  rw [hcomp, watsonU2_volume_restrict_Icc _ h12_mem]
  simp [Fin.sum_univ_two]
  norm_num

/-- Nonemptiness of the sample is necessary in `integral_empiricalCdf_eq`: for the empty sample
`Fin.elim0`, the integral of `empiricalCdf` is `0`, whereas `1 - 0 / 0 = 1`. -/
example :
    ∫ t, empiricalCdf (Fin.elim0 : Fin 0 → ℝ) t ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0 ∧
      1 - (∑ i : Fin 0, (volume.restrict (Icc (0 : ℝ) 1)).real (Iio (Fin.elim0 i))) /
        Fintype.card (Fin 0) = 1 := by
  simp

end MeasureTheory.Measure
