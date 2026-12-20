/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Nonparametric.GoodnessOfFit
import TauCeti.Algebra.BigOperators.Fin.IncreasingPairs
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Quantile

/-!
# The order-statistic formula for the Cramér–von Mises statistic

For a probability law `P` on the line with continuous distribution function `F` and a sample `x`
of size `n`, the Cramér–von Mises statistic `n ∫ (F_x - F)² dP` is a polynomial in the values
`F (x i)`. For a sorted sample `x 0 ≤ ⋯ ≤ x (n - 1)` it is
`1 / (12 n) + ∑ᵢ (F (x i) - (2 i + 1) / (2 n))²`, with a zero-based index `i`.

The proof substitutes `u = F t`. For continuous `F` the law of `F` under `P` is the uniform law on
`[0, 1]`, and `P`-almost every `t` has `F t ≠ F (x i)` for all `i`, so that `x i ≤ t` exactly when
`F (x i) ≤ F t`: the empirical distribution function of `x` at `t` is that of the transformed
sample `F ∘ x` at `F t`. The statistic of a sample `c` in `[0, 1]` for the uniform law is computed
by expanding the square: `∫₀¹ (1[a ≤ v] - v) (1[b ≤ v] - v) dv = 1/3 + (a² + b²)/2 - max a b`.

## Main results

* `MeasureTheory.Measure.empiricalCdf_cdf_comp_ae_eq`: for continuous `F`, the empirical
  distribution function of `F ∘ x` at `F t` is that of `x` at `t`, for `P`-almost every `t`.
* `MeasureTheory.Measure.cvmStatistic_eq_cvmStatistic_cdf_comp`: for continuous `F`, the
  Cramér–von Mises statistic of `x` for `P` is the statistic of `F ∘ x` for the uniform law on
  `[0, 1]`.
* `TauCeti.cvmStatistic_volume_restrict_Icc`: for a sample `c` in `[0, 1]` of size `n`, the
  statistic for the uniform law is `∑ᵢ c i ² + n / 3 - n⁻¹ ∑ᵢ ∑ⱼ max (c i) (c j)`.
* `MeasureTheory.Measure.cvmStatistic_eq`: the order-statistic formula
  `1 / (12 n) + ∑ᵢ (F (x i) - (2 i + 1) / (2 n))²` for a sorted sample. For `n = 0` both sides
  are `0`, the left by definition and the right through the junk value `1 / 0 = 0`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Example 12.13,
  pp. 170–171.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

variable {κ : Type*} [Fintype κ]

namespace TauCeti

/-- On `[0, 1]`, the integral of `f` over the levels at least `c ∈ [0, 1]` is its interval
integral from `c` to `1`. -/
private theorem integral_Icc_indicator_Ici {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ v in Icc (0 : ℝ) 1, (Ici c).indicator f v = ∫ v in c..1, f v := by
  have hs : Icc (0 : ℝ) 1 ∩ Ici c = Icc c 1 := by
    ext v
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hc.1.trans h.1, h.2⟩, h.1⟩⟩
  rw [setIntegral_indicator measurableSet_Ici, hs, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hc.2]

/-- The product of two centred indicator terms of the empirical distribution function, as a
combination of indicators. -/
private theorem indicator_sub_mul_indicator_sub (a b : ℝ) :
    (fun v ↦ ((Ici a).indicator 1 v - v) * ((Ici b).indicator 1 v - v)) =
      fun v ↦ (Ici (max a b)).indicator 1 v - (Ici a).indicator id v - (Ici b).indicator id v +
        v ^ 2 := by
  ext v
  simp only [indicator_apply, mem_Ici, max_le_iff, Pi.one_apply, id]
  by_cases ha : a ≤ v <;> by_cases hb : b ≤ v <;> simp only [ha, hb, and_true, and_false,
    ite_true, ite_false] <;> ring

/-- The product of two centred indicator terms of the empirical distribution function is
integrable on `[0, 1]`. -/
private theorem integrableOn_indicator_sub_mul (a b : ℝ) :
    IntegrableOn (fun v ↦ ((Ici a).indicator 1 v - v) * ((Ici b).indicator 1 v - v))
      (Icc (0 : ℝ) 1) := by
  have hc : IntegrableOn (1 : ℝ → ℝ) (Icc (0 : ℝ) 1) := continuous_const.integrableOn_Icc
  have hid : IntegrableOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) := continuous_id.integrableOn_Icc
  rw [indicator_sub_mul_indicator_sub]
  exact (((hc.indicator measurableSet_Ici).sub (hid.indicator measurableSet_Ici)).sub
    (hid.indicator measurableSet_Ici)).add (continuous_pow 2).integrableOn_Icc

/-- The integral over `[0, 1]` of the product of two centred indicator terms of the empirical
distribution function: `∫₀¹ (1[a ≤ v] - v) (1[b ≤ v] - v) dv = 1/3 + (a² + b²)/2 - max a b`. -/
private theorem integral_Icc_indicator_sub_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ v in Icc (0 : ℝ) 1, ((Ici a).indicator 1 v - v) * ((Ici b).indicator 1 v - v) =
      1 / 3 + (a ^ 2 + b ^ 2) / 2 - max a b := by
  have hm : max a b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans (le_max_left a b), max_le ha.2 hb.2⟩
  have hid : IntegrableOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) := continuous_id.integrableOn_Icc
  have h1 : IntegrableOn ((Ici (max a b)).indicator 1) (Icc (0 : ℝ) 1) :=
    (continuous_const.integrableOn_Icc (f := (1 : ℝ → ℝ))).indicator measurableSet_Ici
  have ha' := hid.indicator (measurableSet_Ici (a := a))
  have hb' := hid.indicator (measurableSet_Ici (a := b))
  rw [indicator_sub_mul_indicator_sub,
    integral_add (f := fun v ↦ (Ici (max a b)).indicator 1 v - (Ici a).indicator id v -
      (Ici b).indicator id v) ((h1.sub ha').sub hb') (continuous_pow 2).integrableOn_Icc,
    integral_sub (f := fun v ↦ (Ici (max a b)).indicator 1 v - (Ici a).indicator id v)
      (h1.sub ha') hb', integral_sub h1 ha',
    integral_Icc_indicator_Ici hm, integral_Icc_indicator_Ici ha, integral_Icc_indicator_Ici hb,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [Pi.one_apply, id, intervalIntegral.integral_const, integral_id, integral_pow,
    smul_eq_mul]
  ring

/-- **The Cramér–von Mises statistic for the uniform law.** For a sample `c` of size `n` with
values in `[0, 1]`, the Cramér–von Mises statistic for the uniform law on `[0, 1]` is
`∑ᵢ c i ² + n / 3 - n⁻¹ ∑ᵢ ∑ⱼ max (c i) (c j)`. For the empty sample both sides are `0`. -/
theorem cvmStatistic_volume_restrict_Icc (c : κ → ℝ) (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) :
    cvmStatistic (volume.restrict (Icc (0 : ℝ) 1)) c =
      ∑ i, c i ^ 2 + Fintype.card κ / 3 -
        (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, max (c i) (c j) := by
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  -- The scaled deviation `n (F_c v - v)` is the sum of the centred indicators of the sample.
  have hdev : ∀ v, n * (empiricalCdf c v - v) = ∑ i, ((Ici (c i)).indicator 1 v - v) := by
    intro v
    rw [mul_sub, card_mul_empiricalCdf, Finset.natCast_card_filter, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
    simp only [indicator_apply, mem_Ici, Pi.one_apply]
  have hpt : ∀ v, n * (empiricalCdf c v - v) ^ 2 =
      n⁻¹ * ∑ i, ∑ j, ((Ici (c i)).indicator 1 v - v) * ((Ici (c j)).indicator 1 v - v) := by
    intro v
    rw [← Finset.sum_mul_sum, ← sq, ← hdev, mul_pow]
    rcases eq_or_ne n 0 with h0 | h0
    · simp [h0]
    · field_simp
  have hae : (fun v ↦ n * (empiricalCdf c v - cdf (volume.restrict (Icc (0 : ℝ) 1)) v) ^ 2)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun v ↦
        n⁻¹ * ∑ i, ∑ j, ((Ici (c i)).indicator 1 v - v) * ((Ici (c j)).indicator 1 v - v) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [Probability.cdf_volume_restrict_Icc_zero_one hv, hpt]
  have hpair : ∀ i, ∫ v in Icc (0 : ℝ) 1, ∑ j,
      ((Ici (c i)).indicator 1 v - v) * ((Ici (c j)).indicator 1 v - v) =
        ∑ j, (1 / 3 + (c i ^ 2 + c j ^ 2) / 2 - max (c i) (c j)) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ integrableOn_indicator_sub_mul (c i) (c j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_Icc_indicator_sub_mul (hc i) (hc j)
  rw [cvmStatistic_def, ← hn, ← integral_const_mul, integral_congr_ae hae, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrableOn_indicator_sub_mul (c i) (c j)]
  simp only [hpair, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← hn]
  rcases eq_or_ne n 0 with h0 | h0
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (by simpa [hn] using h0)
    simp [h0]
  · field_simp
    rw [← Finset.mul_sum]
    ring

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- For a probability law `P` with continuous distribution function `F`, the empirical
distribution function of the transformed sample `F ∘ x` at `F t` is the empirical distribution
function of `x` at `t`, for `P`-almost every `t`: almost surely `F t` differs from every
`F (x i)`, and then `x i ≤ t` exactly when `F (x i) ≤ F t`. -/
theorem empiricalCdf_cdf_comp_ae_eq (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    (fun t ↦ empiricalCdf (fun i ↦ cdf P (x i)) (cdf P t)) =ᵐ[P] empiricalCdf x := by
  have := (continuous_cdf_iff P).1 hP
  -- The law of `F` under `P` is uniform on `[0, 1]`, which has no atoms.
  have hne : ∀ i, ∀ᵐ t ∂P, cdf P t ≠ cdf P (x i) := fun i ↦
    ae_of_ae_map (p := fun v ↦ v ≠ cdf P (x i)) (cdf P).mono.measurable.aemeasurable
      (by rw [cdf_map_eq_volume_restrict]; exact Measure.ae_ne _ _)
  filter_upwards [ae_all_iff.2 hne] with t ht
  rw [empiricalCdf_eq_card_filter_div, empiricalCdf_eq_card_filter_div]
  congr 3
  refine Finset.filter_congr fun i _ ↦ ⟨fun h ↦ ?_, fun h ↦ monotone_cdf P h⟩
  by_contra hlt
  exact ht i (le_antisymm (monotone_cdf P (not_le.1 hlt).le) h)

/-- **The Cramér–von Mises statistic after the probability integral transform.** For a
probability law `P` with continuous distribution function `F`, the Cramér–von Mises statistic of
a sample `x` for `P` is the statistic of the transformed sample `F ∘ x` for the uniform law on
`[0, 1]`. -/
theorem cvmStatistic_eq_cvmStatistic_cdf_comp (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : κ → ℝ) :
    cvmStatistic P x = cvmStatistic (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ cdf P (x i)) := by
  have := (continuous_cdf_iff P).1 hP
  set U := volume.restrict (Icc (0 : ℝ) 1)
  set g : ℝ → ℝ := fun v ↦ (empiricalCdf (fun i ↦ cdf P (x i)) v - cdf U v) ^ 2
  have hg : Measurable g :=
    ((monotone_empiricalCdf _).measurable.sub (cdf U).mono.measurable).pow_const 2
  rw [cvmStatistic_def, cvmStatistic_def]
  congr 1
  calc ∫ t, (empiricalCdf x t - cdf P t) ^ 2 ∂P = ∫ t, g (cdf P t) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [empiricalCdf_cdf_comp_ae_eq P hP x] with t ht
        rw [← ht]
        simp only [g, U, Probability.cdf_volume_restrict_Icc_zero_one
          ⟨cdf_nonneg P t, cdf_le_one P t⟩]
    _ = ∫ v, g v ∂(P.map (cdf P)) :=
        (integral_map (cdf P).mono.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ v, g v ∂U := by rw [cdf_map_eq_volume_restrict]

/-- **The order-statistic formula for the Cramér–von Mises statistic.** For a probability law
`P` with continuous distribution function `F` and a sorted sample `x 0 ≤ ⋯ ≤ x (n - 1)`, the
Cramér–von Mises statistic is `1 / (12 n) + ∑ᵢ (F (x i) - (2 i + 1) / (2 n))²`, with a zero-based
index `i`. For `n = 0` both sides are `0`, the right one through the junk value `1 / 0 = 0`. -/
theorem cvmStatistic_eq {n : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) (x : Fin n → ℝ) (hx : Monotone x) :
    cvmStatistic P x = 1 / (12 * n) + ∑ i : Fin n, (cdf P (x i) - (2 * i + 1) / (2 * n)) ^ 2 := by
  rw [cvmStatistic_eq_cvmStatistic_cdf_comp P hP,
    cvmStatistic_volume_restrict_Icc _ fun i ↦ ⟨cdf_nonneg P (x i), cdf_le_one P (x i)⟩,
    Fin.sum_sum_max_of_monotone (u := fun i ↦ cdf P (x i)) ((monotone_cdf P).comp hx),
    Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  -- The sum of the first `n` odd squares is `n (4 n² - 1) / 3`.
  have hodd : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (2 * (k : ℝ) + 1) ^ 2 = (m : ℝ) * (4 * (m : ℝ) ^ 2 - 1) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsq : ∑ i : Fin n, (2 * (i : ℝ) + 1) ^ 2 = (n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / 3 :=
    (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (2 * (k : ℝ) + 1) ^ 2) n).trans (hodd n)
  have hterm : ∀ i : Fin n, (cdf P (x i) - (2 * i + 1) / (2 * n)) ^ 2 =
      cdf P (x i) ^ 2 - (n : ℝ)⁻¹ * ((2 * i + 1) * cdf P (x i)) +
        (2 * i + 1) ^ 2 / (4 * (n : ℝ) ^ 2) := by
    intro i
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, hsq]
  simp only [nsmul_eq_mul]
  push_cast
  field_simp
  ring

end MeasureTheory.Measure
