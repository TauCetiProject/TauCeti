/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Statistics.Learning.Rademacher.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Algebra.Order.Group.Indicator
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Statistics.Asymptotic.EmpiricalProcess.VCCovering
import TauCeti.Statistics.Learning.Rademacher.EntropyIntegral
import TauCeti.Statistics.Learning.Rademacher.Symmetrization

/-!
# Rademacher complexity and expected uniform deviation of VC classes

Let `s t`, for `t : T`, be a family of sets of VC dimension at most `d`. On every sample of size
`n`, the class of their indicators has empirical Rademacher complexity at most `20 √(d / n)`. By
symmetrization, for a countable family of null measurable sets and an i.i.d. sample of size `n ≥ 1`
from a probability measure `P`, the expected supremum over `t` of `P_n (s t) - P (s t)`, and that of
`P (s t) - P_n (s t)`, are at most `40 √(d / n)`, where `P_n` is the empirical measure.

There is no factor `log n`, in contrast to the bounds that combine Massart's lemma with the
Sauer–Shelah lemma. The suprema are those of the signed differences, which is why the bounds vanish
for a single set, whose VC dimension is `0`. The expected supremum of the absolute values does not:
it is positive for a single set of probability `1 / 2`.

## Main results

* `TauCeti.empiricalRademacherComplexity_indicator_le_of_vcDimSet_le`: the bound on the empirical
  Rademacher complexity.
* `MeasureTheory.Measure.integral_iSup_empiricalMean_indicator_sub_measureReal_le` and
  `MeasureTheory.Measure.integral_iSup_measureReal_sub_empiricalMean_indicator_le`: the bounds on
  the expected uniform deviations, for countable families of null measurable sets.

## Implementation notes

The proof applies Dudley's entropy bound
(`TauCeti.ofReal_sqrt_mul_toENNReal_empiricalRademacherComplexity_le_entropyIntegral`) with the
covering bound `MeasureTheory.Measure.exists_finset_measureReal_symmDiff_lt_of_vcDimSet_le` for the
empirical measure of the sample. The distance of two indicators in `L²` of that measure is the
square root of the measure of the symmetric difference, so at most `(6 / ε²) ^ (2 d)` balls of
radius `ε` cover the class, and its entropy integral is at most
`√d ∫_0^{1/2} (2 log (6 / ε²))^{1/2} dε ≤ (5 / 3) √d`.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Corollary 7.18.
* R. M. Dudley, *Central limit theorems for empirical measures*, Annals of Probability 6 (1978),
  899–929.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal symmDiff

namespace TauCeti

variable {T Z : Type*} {n d : ℕ} {s : T → Set Z}

/-- `∫_0^{1/2} (2 log (6 / ε²))^{1/2} dε ≤ 5 / 3`. -/
private theorem setLIntegral_sqrt_two_mul_log_le :
    ∫⁻ ε in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal √(2 * log (6 / ε ^ 2)) ≤
      ENNReal.ofReal (5 / 3) := by
  set g : ℝ → ℝ := fun ε ↦ 5 / 16 * (log 6 - 2 * log ε) + 8 / 5
  -- the arithmetic and geometric means of `2 log (6 / ε²)` and `(16 / 5)²`
  have hle : ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), √(2 * log (6 / ε ^ 2)) ≤ g ε := fun ε hε ↦ by
    have hlog : log (6 / ε ^ 2) = log 6 - 2 * log ε := by
      rw [log_div (by norm_num) (pow_ne_zero 2 hε.1.ne'), log_pow, Nat.cast_ofNat]
    have h0 : 0 ≤ log (6 / ε ^ 2) := log_nonneg <| (one_le_div (pow_pos hε.1 2)).2 <|
      (pow_le_pow_left₀ hε.1.le hε.2 2).trans (by norm_num)
    rw [hlog] at h0 ⊢
    refine sqrt_le_iff.2 ⟨add_nonneg (mul_nonneg (by norm_num) h0) (by norm_num), ?_⟩
    simp only [g]
    linarith only [sq_nonneg (5 / 16 * (log 6 - 2 * log ε) - 8 / 5)]
  have hlogi : IntervalIntegrable log volume 0 (1 / 2) := intervalIntegral.intervalIntegrable_log'
  have hgi : IntervalIntegrable g volume 0 (1 / 2) :=
    (((intervalIntegrable_const (c := log 6)).sub (hlogi.const_mul 2)).const_mul _).add
      intervalIntegrable_const
  have hval : ∫ ε in (0 : ℝ)..(1 / 2), g ε ≤ 5 / 3 := by
    have h6 : log 6 ≤ 3 * log 2 := by
      rw [← Nat.cast_ofNat (n := 3), ← log_pow]
      exact log_le_log (by norm_num) (by norm_num)
    have h2 : log (1 / 2) = -log 2 := by rw [one_div, log_inv]
    have hsub : ∫ ε in (0 : ℝ)..(1 / 2), (log 6 - 2 * log ε) = log 6 / 2 + log 2 + 1 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hlogi.const_mul 2),
        intervalIntegral.integral_const_mul, integral_log, h2]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_const.sub (hlogi.const_mul 2)).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hsub]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    linarith only [h6, log_two_lt_d9]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hgi
  rw [intervalIntegral.integral_of_le (by norm_num)] at hval
  refine (setLIntegral_mono' measurableSet_Ioc fun ε hε ↦
    ENNReal.ofReal_le_ofReal (hle ε hε)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hgi
    ((ae_restrict_iff' measurableSet_Ioc).2
      (.of_forall fun ε hε ↦ (sqrt_nonneg _).trans (hle ε hε)))]
  exact ENNReal.ofReal_le_ofReal hval

private theorem indicator_one_mem_Icc (t : T) (w : Z) :
    (s t).indicator (1 : Z → ℝ) w ∈ Set.Icc 0 1 :=
  ⟨Set.indicator_one_nonneg _ w, Set.indicator_one_le_one _ w⟩

private theorem abs_indicator_one_le (z : Fin n → Z) (t : T) (i : Fin n) :
    |(s t).indicator (1 : Z → ℝ) (z i)| ≤ 1 := by
  rw [abs_of_nonneg (Set.indicator_one_nonneg _ _)]
  exact Set.indicator_one_le_one _ _

/-- The canonical distance of the Rademacher process of a class of indicators is the square root of
the proportion of sample points in the symmetric difference. -/
private theorem canonicalDist_rademacherProcess_indicator (s : T → Set Z)
    (z : Fin n → Z) (t t' : T) :
    canonicalDist (rademacherProcess (fun t ↦ (s t).indicator 1) z) (uniformOn Set.univ) t t' =
      √((uniformOn (Set.univ : Set (Fin n))).real (z ⁻¹' (s t ∆ s t'))) := by
  classical
  refine (canonicalDist_rademacherProcess (fun t ↦ (s t).indicator 1) z t t').trans ?_
  have h (i : Fin n) : ((s t).indicator (1 : Z → ℝ) (z i) - (s t').indicator 1 (z i)) ^ 2 =
      if i ∈ z ⁻¹' (s t ∆ s t') then 1 else 0 := by
    by_cases h₁ : z i ∈ s t <;> by_cases h₂ : z i ∈ s t' <;> simp [h₁, h₂, Set.mem_symmDiff]
  simp_rw [h]
  rw [sum_boole, Probability.uniformOn_univ_real, Set.ncard_eq_toFinset_card', Nat.card_fin]
  congr 4
  ext i
  rw [mem_filter, Set.mem_toFinset]
  exact and_iff_right (mem_univ i)

/-- The entropy of a family of sets of VC dimension at most `d` for the canonical distance of the
Rademacher process on a sample, from the covering bound for the empirical measure of the sample. -/
private theorem sqrtEntropy_indicator_le [NeZero n] [Nonempty T] (hd : (Set.range s).vcDimSet ≤ d)
    (z : Fin n → Z) {ε : ℝ} (hε : 0 < ε) (hε6 : ε ^ 2 ≤ 6) :
    sqrtEntropy (rademacherProcess (fun t ↦ (s t).indicator 1) z) (uniformOn Set.univ) ε ≤
      ENNReal.ofReal √d * ENNReal.ofReal √(2 * log (6 / ε ^ 2)) := by
  classical
  let : MeasurableSpace Z := ⊤
  have hz : Measurable z := measurable_of_finite z
  have : IsProbabilityMeasure ((uniformOn (Set.univ : Set (Fin n))).map z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 inferInstance
  obtain ⟨G, hG, hcard, hcov⟩ :=
    Measure.exists_finset_measureReal_symmDiff_lt_of_vcDimSet_le
      ((uniformOn (Set.univ : Set (Fin n))).map z) hd
      (fun A _ ↦ (MeasurableSpace.measurableSet_top (s := A)).nullMeasurableSet)
      (pow_pos hε 2) hε6
  -- choose a member of the class for each set of the cover
  choose! r hr using fun A (hA : A ∈ G) ↦ hG hA
  have hN : canonicalCoveringNumber (rademacherProcess (fun t ↦ (s t).indicator 1) z)
      (uniformOn Set.univ) ε ≤ #G := by
    refine (canonicalCoveringNumber_le_card (C := G.image r) fun t ↦ ?_).trans
      (by exact_mod_cast card_image_le)
    obtain ⟨B, hB, hlt⟩ := hcov (s t) (Set.mem_range_self t)
    refine ⟨r B, mem_image_of_mem r hB, ?_⟩
    rw [canonicalDist_rademacherProcess_indicator, hr B hB]
    rw [map_measureReal_apply hz MeasurableSpace.measurableSet_top] at hlt
    exact sqrt_le_iff.2 ⟨hε.le, hlt.le⟩
  have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hN
  rw [sqrtEntropy_of_ne_top hfin, ← ENNReal.ofReal_mul (sqrt_nonneg _), ← sqrt_mul d.cast_nonneg]
  refine ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
  have hN' : ((canonicalCoveringNumber (rademacherProcess (fun t ↦ (s t).indicator 1) z)
      (uniformOn Set.univ) ε).toNat : ℝ) ≤ (6 / ε ^ 2) ^ (2 * d) :=
    (Nat.cast_le.2 (ENat.toNat_le_of_le_natCast hN)).trans hcard
  refine (log_le_log (Nat.cast_pos.2 (ENat.toNat_pos
    (one_pos.trans_le (one_le_canonicalCoveringNumber ε)).ne' hfin)) hN').trans_eq ?_
  rw [log_pow]
  push_cast
  ring

/-- The real form of `TauCeti.empiricalRademacherComplexity_indicator_le_of_vcDimSet_le`. -/
private theorem toReal_empiricalRademacherComplexity_indicator_le
    (hd : (Set.range s).vcDimSet ≤ d) (z : Fin n → Z) :
    (empiricalRademacherComplexity (fun t ↦ (s t).indicator 1) z).toReal ≤ 20 * √(d / n) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · rw [empiricalRademacherComplexity_of_isEmpty, EReal.toReal_bot]
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  -- the class has diameter at most `1`, so the entropy integral stops at `1 / 2`
  have hdiam : canonicalDiam (rademacherProcess (fun t ↦ (s t).indicator 1) z)
      (uniformOn Set.univ) ≤ 1 :=
    canonicalDiam_le_iff.2 fun t t' ↦ by
      rw [canonicalDist_rademacherProcess_indicator, ENNReal.ofReal_le_one]
      exact sqrt_le_one.2 measureReal_le_one
  have hsub : {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ 1 / 2} ⊆ Set.Ioc 0 (1 / 2) := fun ε hε ↦
    ⟨hε.1, by simpa using (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 hε.2⟩
  have hJ : entropyIntegral (rademacherProcess (fun t ↦ (s t).indicator 1) z)
      (uniformOn Set.univ) (1 / 2) ≤
        ENNReal.ofReal √d * ENNReal.ofReal (5 / 3) := by
    rw [entropyIntegral_def]
    calc _ ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal √d * ENNReal.ofReal √(2 * log (6 / ε ^ 2)) :=
        (lintegral_mono_set hsub).trans <| setLIntegral_mono' measurableSet_Ioc fun ε hε ↦
          sqrtEntropy_indicator_le hd z hε.1
            ((pow_le_pow_left₀ hε.1.le hε.2 2).trans (by norm_num))
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right setLIntegral_sqrt_two_mul_log_le _
  have hR : empiricalRademacherComplexity (fun t ↦ (s t).indicator 1) z ≠ ⊤ := by
    rw [empiricalRademacherComplexity_eq_coe _ z (abs_indicator_one_le z)]
    exact EReal.coe_ne_top _
  have h : √n * (empiricalRademacherComplexity (fun t ↦ (s t).indicator 1) z).toReal ≤
      12 * (√d * (5 / 3)) := by
    have h := (ofReal_sqrt_mul_toENNReal_empiricalRademacherComplexity_le_entropyIntegral
      (fun t ↦ (s t).indicator 1) z).trans (mul_le_mul_right
        ((entropyIntegral_mono (ENNReal.div_le_div_right hdiam 2)).trans hJ) 12)
    rw [EReal.toENNReal_of_ne_top hR, ← ENNReal.ofReal_mul (sqrt_nonneg _),
      ← ENNReal.ofReal_mul (sqrt_nonneg _)] at h
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rwa [ENNReal.ofReal_mul (p := 12) (by norm_num), ENNReal.ofReal_ofNat]
  rw [sqrt_div d.cast_nonneg, ← mul_div_assoc, le_div_iff₀ (sqrt_pos.2 (Nat.cast_pos.2 hn))]
  linarith only [h]

/-- **Rademacher complexity of a VC class.** If the sets `s t` form a family of VC dimension at
most `d`, the class of their indicators has empirical Rademacher complexity at most
`20 √(d / n)` on every sample `z` of size `n`. No measurability is assumed. For `d = 0` the family
has at most one member and both sides are `0`, unless it is empty. -/
theorem empiricalRademacherComplexity_indicator_le_of_vcDimSet_le
    (hd : (Set.range s).vcDimSet ≤ d) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t ↦ (s t).indicator 1) z ≤
      ((20 * √(d / n) : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have h := toReal_empiricalRademacherComplexity_indicator_le hd z
  rw [empiricalRademacherComplexity_eq_coe _ z (abs_indicator_one_le z)] at h ⊢
  exact EReal.coe_le_coe h

variable [MeasurableSpace Z]

/-- Null measurable sets `s t` agree almost everywhere with measurable sets `s' t`. For a countable
family, the indicators then agree on almost every sample, so the bound on the complexity passes to
the family `s'` and can be integrated over the sample. -/
private theorem exists_measurableSet_integral_toReal_empiricalRademacherComplexity_le [Countable T]
    (P : Measure Z) [IsProbabilityMeasure P] (hs : ∀ t, NullMeasurableSet (s t) P)
    (hd : (Set.range s).vcDimSet ≤ d) (n : ℕ) :
    ∃ s' : T → Set Z, (∀ t, MeasurableSet (s' t)) ∧ (∀ t, P.real (s' t) = P.real (s t)) ∧
      (∀ᵐ z ∂Measure.pi fun _ : Fin n ↦ P, ∀ t i,
        (s' t).indicator (1 : Z → ℝ) (z i) = (s t).indicator 1 (z i)) ∧
      ∫ z, (empiricalRademacherComplexity (fun t ↦ (s' t).indicator 1) z).toReal
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 20 * √(d / n) := by
  have hae : ∀ᵐ z ∂Measure.pi fun _ : Fin n ↦ P, ∀ t i,
      (toMeasurable P (s t)).indicator (1 : Z → ℝ) (z i) = (s t).indicator 1 (z i) :=
    ae_all_iff.2 fun t ↦ ae_all_iff.2 fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ P) i).ae
        (indicator_ae_eq_of_ae_eq_set (f := (1 : Z → ℝ)) (hs t).toMeasurable_ae_eq)
  refine ⟨fun t ↦ toMeasurable P (s t), fun t ↦ measurableSet_toMeasurable P (s t),
    fun t ↦ by simp only [measureReal_def, measure_toMeasurable], hae, ?_⟩
  have hi : Integrable (fun z ↦ (empiricalRademacherComplexity
      (fun t ↦ (toMeasurable P (s t)).indicator 1) z).toReal) (Measure.pi fun _ : Fin n ↦ P) :=
    .of_bound (measurable_toReal_empiricalRademacherComplexity fun t ↦
      measurable_one.indicator (measurableSet_toMeasurable P (s t))).aestronglyMeasurable |1|
      (.of_forall fun z ↦ abs_toReal_empiricalRademacherComplexity_le _ z (abs_indicator_one_le z))
  refine (integral_mono_ae hi (integrable_const (20 * √(d / n))) ?_).trans_eq (by simp)
  filter_upwards [hae] with z hz
  have h := toReal_empiricalRademacherComplexity_indicator_le hd z
  rw [empiricalRademacherComplexity_def] at h ⊢
  simpa only [hz] using h

/-- **Expected uniform deviation over a VC class.** For a countable family of null measurable sets
`s t` of VC dimension at most `d` and an i.i.d. sample of size `n` from a probability measure `P`,
the expected supremum of the differences `P_n (s t) - P (s t)` between empirical frequency and
probability is at most `40 √(d / n)`. For `n = 0`, where `P_n = 0`, both sides are `0`. -/
theorem _root_.MeasureTheory.Measure.integral_iSup_empiricalMean_indicator_sub_measureReal_le
    [Countable T] (P : Measure Z) [IsProbabilityMeasure P] (hs : ∀ t, NullMeasurableSet (s t) P)
    (hd : (Set.range s).vcDimSet ≤ d) (n : ℕ) :
    ∫ z, ⨆ t, (empiricalMean ((s t).indicator 1) z - P.real (s t)) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      40 * √(d / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (integral_nonpos fun z ↦ Real.iSup_nonpos fun t ↦ ?_).trans (by positivity)
    simp
  obtain ⟨s', hs', hP, hae, hR⟩ :=
    exists_measurableSet_integral_toReal_empiricalRademacherComplexity_le P hs hd n
  have h := P.integral_iSup_empiricalMean_sub_le (f := fun t ↦ (s' t).indicator 1)
    (fun t ↦ measurable_one.indicator (hs' t)) (indicator_one_mem_Icc (s := s')) hn
  simp only [integral_indicator_one (hs' _), hP] at h
  refine (integral_congr_ae ?_).trans_le (h.trans (by linarith only [hR]))
  filter_upwards [hae] with z hz
  simp only [empiricalMean_eq_expect, hz]

/-- **Expected uniform deviation over a VC class, lower deviations.** For a countable family of
null measurable sets `s t` of VC dimension at most `d` and an i.i.d. sample of size `n ≥ 1` from a
probability measure `P`, the expected supremum of the differences `P (s t) - P_n (s t)` between
probability and empirical frequency is at most `40 √(d / n)`. -/
theorem _root_.MeasureTheory.Measure.integral_iSup_measureReal_sub_empiricalMean_indicator_le
    [Countable T] (P : Measure Z) [IsProbabilityMeasure P] (hs : ∀ t, NullMeasurableSet (s t) P)
    (hd : (Set.range s).vcDimSet ≤ d) (hn : 0 < n) :
    ∫ z, ⨆ t, (P.real (s t) - empiricalMean ((s t).indicator 1) z) ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      40 * √(d / n) := by
  obtain ⟨s', hs', hP, hae, hR⟩ :=
    exists_measurableSet_integral_toReal_empiricalRademacherComplexity_le P hs hd n
  have h := P.integral_iSup_integral_sub_empiricalMean_le (f := fun t ↦ (s' t).indicator 1)
    (fun t ↦ measurable_one.indicator (hs' t)) (indicator_one_mem_Icc (s := s')) hn
  simp only [integral_indicator_one (hs' _), hP] at h
  refine (integral_congr_ae ?_).trans_le (h.trans (by linarith only [hR]))
  filter_upwards [hae] with z hz
  simp only [empiricalMean_eq_expect, hz]

end TauCeti
