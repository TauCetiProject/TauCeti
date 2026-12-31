/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Statistics.Learning.Rademacher.EntropyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Algebra.Order.Group.Indicator
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Sqrt
import TauCeti.Statistics.Asymptotic.EmpiricalProcess.VCCovering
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

* `TauCeti.sqrtEntropy_rademacherProcess_indicator_le_of_vcDimSet_le`: the entropy of the class at
  every radius `ε > 0`.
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
square root of the measure of the symmetric difference, so for `0 < ε ≤ √6` at most
`(6 / ε²) ^ (2 d)` balls of radius `ε` cover the class. The class has diameter at most `1`, so its
entropy integral is at most `2 √d ∫_0^{1/2} (log (√6 / ε))^{1/2} dε ≤ (5 / 3) √d`.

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

/-- The Rademacher process of a class of indicators has canonical diameter at most `1`. -/
private theorem canonicalDiam_rademacherProcess_indicator_le_one (s : T → Set Z) (z : Fin n → Z) :
    canonicalDiam (rademacherProcess (fun t ↦ (s t).indicator 1) z) (uniformOn Set.univ) ≤ 1 := by
  refine canonicalDiam_le_iff.2 fun t t' ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [canonicalDist_rademacherProcess]
  have : NeZero n := ⟨hn.ne'⟩
  rw [canonicalDist_rademacherProcess_indicator, ENNReal.ofReal_le_one]
  exact sqrt_le_one.2 measureReal_le_one

/-- **Entropy of a VC class.** If the sets `s t` form a family of VC dimension at most `d`, then on
every sample the class of their indicators has entropy `log N(ε) ≤ 4 d log (√6 / ε)` at every radius
`0 < ε ≤ √6`, for the canonical distance of its Rademacher process. This is stated for the square
roots, where it holds for every `ε > 0`: for `ε ≥ √6` both sides are `0`. -/
theorem sqrtEntropy_rademacherProcess_indicator_le_of_vcDimSet_le
    (hd : (Set.range s).vcDimSet ≤ d) (z : Fin n → Z) {ε : ℝ} (hε : 0 < ε) :
    sqrtEntropy (rademacherProcess (fun t ↦ (s t).indicator 1) z) (uniformOn Set.univ) ε ≤
      ENNReal.ofReal (2 * √(d * log (√6 / ε))) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [sqrtEntropy_def]
  -- from radius `1` on, one ball covers the class
  rcases le_or_gt 1 ε with hε1 | hε1
  · rw [sqrtEntropy_eq_zero_of_canonicalDiam_le hε.le
      ((canonicalDiam_rademacherProcess_indicator_le_one s z).trans (ENNReal.one_le_ofReal.2 hε1))]
    exact zero_le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [sqrtEntropy_eq_zero_of_canonicalDiam_le hε.le
      (canonicalDiam_le_iff.2 fun t t' ↦ by simp [canonicalDist_rademacherProcess])]
    exact zero_le
  have : NeZero n := ⟨hn.ne'⟩
  classical
  let : MeasurableSpace Z := ⊤
  have hz : Measurable z := measurable_of_finite z
  have : IsProbabilityMeasure ((uniformOn (Set.univ : Set (Fin n))).map z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 inferInstance
  obtain ⟨G, hG, hcard, hcov⟩ :=
    Measure.exists_finset_measureReal_symmDiff_lt_of_vcDimSet_le
      ((uniformOn (Set.univ : Set (Fin n))).map z) hd
      (fun A _ B _ _ ↦ (MeasurableSpace.measurableSet_top (s := A ∆ B)).nullMeasurableSet)
      (pow_pos hε 2) ((pow_le_one₀ hε.le hε1.le).trans (by norm_num))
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
  have h := log_le_log (Nat.cast_pos.2 (ENat.toNat_pos
    (one_pos.trans_le (one_le_canonicalCoveringNumber ε)).ne' hfin))
    ((Nat.cast_le.2 (ENat.toNat_le_of_le_natCast hN)).trans hcard)
  have h6 : (6 : ℝ) / ε ^ 2 = (√6 / ε) ^ 2 := by rw [div_pow, sq_sqrt (by norm_num)]
  rw [h6, ← pow_mul, log_pow] at h
  rw [sqrtEntropy_of_ne_top hfin, ← sqrt_sq zero_le_two, ← sqrt_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (h.trans_eq ?_))
  push_cast
  ring

/-- `(log (√6 / (1 / 2)) + 1)^{1/2} ≤ 5 / 3`. -/
private theorem sqrt_log_add_one_le : √(log (√6 / (1 / 2)) + 1) ≤ 5 / 3 := by
  have h : log ((√6 / (1 / 2)) ^ 2) ≤ log (2 ^ 5) := by
    refine log_le_log (by positivity) ?_
    rw [div_pow, sq_sqrt (by norm_num)]
    norm_num
  rw [log_pow, log_pow] at h
  push_cast at h
  exact sqrt_le_iff.2 ⟨by norm_num, by linarith only [h, log_two_lt_d9]⟩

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
  have hsub : {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ 1 / 2} ⊆ Set.Ioc 0 (1 / 2) := fun ε hε ↦
    ⟨hε.1, by simpa using (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 hε.2⟩
  have hJ : entropyIntegral (rademacherProcess (fun t ↦ (s t).indicator 1) z)
      (uniformOn Set.univ) (1 / 2) ≤ ENNReal.ofReal (√d * (5 / 3)) := by
    rw [entropyIntegral_def]
    calc _ ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (2 * √d) * ENNReal.ofReal √(log (√6 / ε)) :=
        (lintegral_mono_set hsub).trans <| setLIntegral_mono' measurableSet_Ioc fun ε hε ↦
          (sqrtEntropy_rademacherProcess_indicator_le_of_vcDimSet_le hd z hε.1).trans_eq <| by
            rw [sqrt_mul d.cast_nonneg, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * √d) * ENNReal.ofReal (1 / 2 * (5 / 3)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right ((lintegral_Ioc_sqrt_log_div_le ?_).trans <|
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left sqrt_log_add_one_le ?_)) _
        · exact le_sqrt_of_sq_le (by norm_num)
        · norm_num
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hR : empiricalRademacherComplexity (fun t ↦ (s t).indicator 1) z ≠ ⊤ := by
    rw [empiricalRademacherComplexity_eq_coe _ z fun t i ↦ (s t).abs_indicator_one_le_one (z i)]
    exact EReal.coe_ne_top _
  have h : √n * (empiricalRademacherComplexity (fun t ↦ (s t).indicator 1) z).toReal ≤
      12 * (√d * (5 / 3)) := by
    have h := (ofReal_sqrt_mul_toENNReal_empiricalRademacherComplexity_le_entropyIntegral
      (fun t ↦ (s t).indicator 1) z).trans (mul_le_mul_right
        ((entropyIntegral_mono (ENNReal.div_le_div_right
          (canonicalDiam_rademacherProcess_indicator_le_one s z) 2)).trans hJ) 12)
    rw [EReal.toENNReal_of_ne_top hR, ← ENNReal.ofReal_mul (sqrt_nonneg _)] at h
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
  rw [empiricalRademacherComplexity_eq_coe _ z fun t i ↦ (s t).abs_indicator_one_le_one (z i)]
    at h ⊢
  rw [EReal.toReal_coe] at h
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
      (.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le <|
        abs_toReal_empiricalRademacherComplexity_le _ z fun _ i ↦
          Set.abs_indicator_one_le_one _ (z i))
  refine (integral_mono_ae hi (integrable_const (20 * √(d / n))) ?_).trans_eq (by simp)
  filter_upwards [hae] with z hz
  have h := toReal_empiricalRademacherComplexity_indicator_le hd z
  rw [empiricalRademacherComplexity_def] at h ⊢
  simpa only [hz] using h

/-- **Expected uniform deviation over a VC class.** For a countable family of null measurable sets
`s t` of VC dimension at most `d` and an i.i.d. sample of size `n` from a probability measure `P`,
the expected supremum of the differences `P_n (s t) - P (s t)` between empirical frequency and
probability is at most `40 √(d / n)`. For `n = 0`, where `P_n = 0`, the left side is at most `0` and
the right side is `0`. -/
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
    (fun t ↦ measurable_one.indicator (hs' t)) (fun t ↦ Set.indicator_one_mem_Icc (s' t)) hn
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
    (fun t ↦ measurable_one.indicator (hs' t)) (fun t ↦ Set.indicator_one_mem_Icc (s' t)) hn
  simp only [integral_indicator_one (hs' _), hP] at h
  refine (integral_congr_ae ?_).trans_le (h.trans (by linarith only [hR]))
  filter_upwards [hae] with z hz
  simp only [empiricalMean_eq_expect, hz]

end TauCeti
