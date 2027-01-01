/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Samples.KolmogorovSmirnov.Basic
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.Cdf.Polya
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Statistics.Samples.Concentration
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# A bounded-differences bound for the Kolmogorov–Smirnov statistic

Changing one observation of a finite sample changes both the empirical distribution function and
the Kolmogorov–Smirnov statistic by at most the reciprocal of the sample size. McDiarmid's
inequality therefore gives concentration of the statistic about its mean. For the uniform law on
`(0, 1)`, a grid of points at the levels `k / n` controls the statistic on the whole line, which
bounds its mean. Every probability law on `ℝ` is the image of this uniform law under its quantile
function, and this transport does not increase the Kolmogorov–Smirnov statistic, so the same mean
bound holds for every probability law. Together these give a finite-sample tail bound for the
statistic, of the type studied by Dvoretzky, Kiefer and Wolfowitz; the constants here come from the
method of bounded differences and are not the sharp constants.

## Main results

In the namespace `MeasureTheory.Measure`:

* `ksStatistic_quantile_comp_le`: transporting a sample in `(0, 1)` by the quantile function
  of `P` does not increase the Kolmogorov–Smirnov statistic.
* `integral_ksStatistic_le`: the expected Kolmogorov–Smirnov statistic of `n ≥ 1` i.i.d.
  observations from any probability measure on `ℝ` is at most
  `√(log (2n + 2) / (2n)) + 1 / n`.
* `measure_ksStatistic_ge_le`: for any sample size, the statistic is at least that bound plus
  `t ≥ 0` with probability at most `exp (-2 n t²)`.

## References

* A. Dvoretzky, J. Kiefer and J. Wolfowitz, *Asymptotic minimax character of the sample
  distribution function and of the classical multinomial estimator*, Ann. Math. Statist. 27 (1956),
  642–669.
* C. McDiarmid, *On the method of bounded differences*, in Surveys in Combinatorics 1989,
  London Math. Soc. Lecture Note Ser. 141, Cambridge University Press, 1989, 148–188.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §19.1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal

namespace MeasureTheory.Measure

open TauCeti

private theorem hasSubgaussianMGF_ksStatistic (P : Measure ℝ) [IsProbabilityMeasure P]
    {n : ℕ} :
    HasSubgaussianMGF
      (fun x : Fin n → ℝ ↦ ksStatistic P x - ∫ y : Fin n → ℝ, ksStatistic P y
        ∂(Measure.pi fun _ : Fin n ↦ P))
      ((n : ℝ≥0) * ((1 / (n : ℝ)).toNNReal / 2) ^ 2)
      (Measure.pi fun _ : Fin n ↦ P) :=
  TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
    (fun _ : Fin n ↦ P) (ksStatistic P) (measurable_ksStatistic P) (1 / n)
    (fun x i b ↦ by
      simpa only [Fintype.card_fin] using abs_ksStatistic_update_sub_ksStatistic_le P x i b)

/-- Transporting a sample with values in `(0, 1)` by the quantile function of `P` gives a
Kolmogorov–Smirnov statistic for `P` no larger than the statistic of the original sample for the
uniform law on `(0, 1)`. The distribution function of `P` may have jumps. -/
theorem ksStatistic_quantile_comp_le {κ : Type*} [Fintype κ] (P : Measure ℝ)
    {u : κ → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    ksStatistic P (fun i ↦ P.quantile (u i)) ≤
      ksStatistic (volume.restrict (Ioo (0 : ℝ) 1)) u := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  rw [ksStatistic_le_iff]
  intro t
  rw [empiricalCdf_quantile_comp P hu]
  rcases (cdf_nonneg P t).eq_or_lt with h0 | h0
  · have he : empiricalCdf u (cdf P t) = 0 := by
      rw [empiricalCdf_eq_card_filter_div]
      have hf : (Finset.univ.filter fun i ↦ u i ≤ cdf P t) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i _ ↦ ?_
        rw [← h0]
        exact not_le.2 (hu i).1
      simp [hf]
    rw [he, ← h0, sub_self, abs_zero]
    exact ksStatistic_nonneg _ _
  · rcases (cdf_le_one P t).eq_or_lt with h1 | h1
    · have he : empiricalCdf u (cdf P t) = 1 := by
        rw [empiricalCdf_eq_card_filter_div]
        have hf : (Finset.univ.filter fun i ↦ u i ≤ cdf P t) = Finset.univ := by
          refine Finset.filter_true_of_mem fun i _ ↦ ?_
          rw [h1]
          exact (hu i).2.le
        simp [hf, Fintype.card_ne_zero]
      rw [he, h1, sub_self, abs_zero]
      exact ksStatistic_nonneg _ _
    · simpa only [TauCeti.Probability.cdf_volume_restrict_Ioo
          (s := cdf P t) ⟨h0, h1⟩] using
        abs_empiricalCdf_sub_cdf_le_ksStatistic (volume.restrict (Ioo (0 : ℝ) 1)) u (cdf P t)

private theorem integral_ksStatistic_le_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : Fin n → ℝ, ksStatistic (volume.restrict (Ioo (0 : ℝ) 1)) x
        ∂(Measure.pi fun _ : Fin n ↦ volume.restrict (Ioo (0 : ℝ) 1))
      ≤ √(Real.log (2 * n + 2) / (2 * n)) + 1 / n := by
  classical
  let P : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hF : Continuous (cdf P) := continuous_cdf_of_noAtoms P
  let q : ℕ → ℝ := fun k ↦ P.quantile ((k : ℝ) / n)
  have hS : (Finset.Ioo 0 n).Nonempty := ⟨1, Finset.mem_Ioo.2 ⟨by omega, by omega⟩⟩
  let μ := Measure.pi fun _ : Fin n ↦ P
  let M : (Fin n → ℝ) → ℝ := fun x ↦
    (Finset.Ioo 0 n).sup' hS fun k ↦ |empiricalCdf x (q k) - cdf P (q k)|
  have hsub : ∀ k ∈ Finset.Ioo 0 n,
      HasSubgaussianMGF (fun x : Fin n → ℝ ↦ empiricalCdf x (q k) - cdf P (q k))
        (4 * n : ℝ≥0)⁻¹ μ := fun k _ ↦ by
    simpa only [empiricalCdf_eq_finiteMean, empiricalMean_eq_finiteMean,
      integral_indicator_Iic_one_eq_cdf, Function.comp_def] using
      hasSubgaussianMGF_empiricalMean_sub_integral (P := P) (n := n)
        (g := (Iic (q k)).indicator 1) (by omega)
        (measurable_const.indicator measurableSet_Iic).aemeasurable
        (ae_of_all _ fun w ↦ by
          rw [Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num)
  have hMint : Integrable M μ :=
    MeasureTheory.integrable_finset_sup' hS (f := fun k (x : Fin n → ℝ) ↦
      |empiricalCdf x (q k) - cdf P (q k)|) fun k hk ↦ (hsub k hk).integrable.abs
  have hgrid (x : Fin n → ℝ) : ksStatistic P x ≤ M x + 1 / n := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [ksStatistic_eq_kolmogorovDist]
    refine kolmogorovDist_le_add_one_div_of_grid hF (by omega) ?_ fun j hj ↦ ?_
    · exact (abs_nonneg _).trans
        (Finset.le_sup' (fun k ↦ |empiricalCdf x (q k) - cdf P (q k)|)
          (show 1 ∈ Finset.Ioo 0 n from Finset.mem_Ioo.2 ⟨by omega, by omega⟩))
    · rw [cdf_empiricalFiniteMeasure]
      exact Finset.le_sup' (fun k ↦ |empiricalCdf x (q k) - cdf P (q k)|) hj
  have hstep : ∫ x, ksStatistic P x ∂μ ≤ ∫ x, M x ∂μ + 1 / n := by
    calc ∫ x, ksStatistic P x ∂μ
        ≤ ∫ x, (M x + 1 / (n : ℝ)) ∂μ := integral_mono (integrable_ksStatistic P μ)
            (hMint.add (integrable_const _)) hgrid
      _ = ∫ x, M x ∂μ + 1 / n := by rw [integral_add hMint (integrable_const _)]; simp [μ]
  have hmax : ∫ x, M x ∂μ ≤
      √(2 * (1 / (4 * n : ℝ)) * Real.log (2 * ((Finset.Ioo 0 n).card : ℝ))) := by
    simpa [one_div] using integral_sup'_abs_le_of_hasSubgaussianMGF hS hsub
  have hcardle : ((Finset.Ioo 0 n).card : ℝ) ≤ n := Nat.cast_le.2 (by simp)
  have hlog : Real.log (2 * ((Finset.Ioo 0 n).card : ℝ)) ≤ Real.log (2 * n + 2) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hS.card_pos) (by linarith)
  have hsqrt : √(2 * (1 / (4 * n : ℝ)) * Real.log (2 * ((Finset.Ioo 0 n).card : ℝ))) ≤
      √(Real.log (2 * n + 2) / (2 * n)) := by
    apply Real.sqrt_le_sqrt
    calc 2 * (1 / (4 * n : ℝ)) * Real.log (2 * ((Finset.Ioo 0 n).card : ℝ))
        = Real.log (2 * ((Finset.Ioo 0 n).card : ℝ)) / (2 * n) := by
          field_simp; ring
      _ ≤ Real.log (2 * n + 2) / (2 * n) :=
          div_le_div_of_nonneg_right hlog (by positivity)
  exact hstep.trans (add_le_add (hmax.trans hsqrt) le_rfl)

/-- The expected Kolmogorov–Smirnov statistic of `n ≥ 1` independent observations from any
probability measure on `ℝ` is at most `√(log (2n + 2) / (2n)) + 1 / n`. -/
theorem integral_ksStatistic_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, ksStatistic P x ∂(Measure.pi fun _ : Fin n ↦ P)
      ≤ √(Real.log (2 * n + 2) / (2 * n)) + 1 / n := by
  by_cases h2 : 2 ≤ n
  · let U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ U
    have hQ : Measurable fun (u : Fin n → ℝ) (i : Fin n) ↦ P.quantile (u i) :=
      measurable_pi_iff.2 fun i ↦ (measurable_quantile P).comp (measurable_pi_apply i)
    have hae : ∀ᵐ u ∂ν, ∀ i : Fin n, u i ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro i
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ U) i).ae
        (ae_restrict_mem measurableSet_Ioo)
    have hint : Integrable (fun u : Fin n → ℝ ↦ ksStatistic P fun i ↦ P.quantile (u i)) ν :=
      Integrable.of_bound ((measurable_ksStatistic P).comp hQ).aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (ksStatistic_nonneg P _)]
          exact ksStatistic_le_one P _)
    calc ∫ x : Fin n → ℝ, ksStatistic P x ∂(Measure.pi fun _ : Fin n ↦ P)
        = ∫ u : Fin n → ℝ, ksStatistic P (fun i ↦ P.quantile (u i)) ∂ν := by
          rw [← map_pi_quantile_volume_Ioo P (Fin n)]
          exact integral_map hQ.aemeasurable (measurable_ksStatistic P).aestronglyMeasurable
      _ ≤ ∫ u : Fin n → ℝ, ksStatistic U u ∂ν :=
          integral_mono_ae hint (integrable_ksStatistic U ν)
            (hae.mono fun u hu ↦ ksStatistic_quantile_comp_le P hu)
      _ ≤ √(Real.log (2 * n + 2) / (2 * n)) + 1 / n :=
          integral_ksStatistic_le_of_two_le h2
  · have hn1 : n = 1 := by omega
    subst hn1
    have hD : Integrable (ksStatistic P : (Fin 1 → ℝ) → ℝ)
        (Measure.pi fun _ : Fin 1 ↦ P) := integrable_ksStatistic P _
    calc ∫ x : Fin 1 → ℝ, ksStatistic P x ∂(Measure.pi fun _ : Fin 1 ↦ P)
        ≤ ∫ _x : Fin 1 → ℝ, (1 : ℝ) ∂(Measure.pi fun _ : Fin 1 ↦ P) :=
          integral_mono hD (integrable_const 1) (fun x ↦ ksStatistic_le_one P x)
      _ = 1 := by simp
      _ ≤ √(Real.log (2 * ((1 : ℕ) : ℝ) + 2) / (2 * ((1 : ℕ) : ℝ))) +
            1 / ((1 : ℕ) : ℝ) := by
          have h := Real.sqrt_nonneg
            (Real.log (2 * ((1 : ℕ) : ℝ) + 2) / (2 * ((1 : ℕ) : ℝ)))
          norm_num at h ⊢
          linarith

/-- **Bounded-differences Dvoretzky–Kiefer–Wolfowitz bound.** For any number `n` of independent
observations from any probability measure on `ℝ` and every `t ≥ 0`, the Kolmogorov–Smirnov
statistic is at least `√(log (2n + 2) / (2n)) + 1 / n + t` with probability at most
`exp (-2 n t²)`. For `n = 0` the right-hand side is `1`. -/
theorem measure_ksStatistic_ge_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real
      {x | √(Real.log (2 * n + 2) / (2 * n)) + 1 / n + t ≤ ksStatistic P x}
      ≤ Real.exp (-2 * n * t ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [measureReal_le_one]
  let μ := Measure.pi fun _ : Fin n ↦ P
  have hmean := integral_ksStatistic_le P hn
  have hsubset :
      {x : Fin n → ℝ | √(Real.log (2 * n + 2) / (2 * n)) + 1 / n + t ≤ ksStatistic P x} ⊆
        {x : Fin n → ℝ | t ≤ ksStatistic P x - ∫ y, ksStatistic P y ∂μ} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  have htail := (hasSubgaussianMGF_ksStatistic P (n := n)).measure_ge_le ht
  rw [show -t ^ 2 /
      (2 * (((n : ℝ≥0) * ((1 / (n : ℝ)).toNNReal / 2) ^ 2 : ℝ≥0) : ℝ)) =
      -2 * n * t ^ 2 by
    have h := TauCeti.Probability.neg_sq_div_two_mul_variance_proxy
      (q := 1) (n := n) (ε := 2 * t)
    simp only [Nat.cast_one, one_pow, mul_one,
      mul_div_cancel_left₀ t (two_ne_zero' ℝ)] at h
    rw [h]
    ring] at htail
  exact (measureReal_mono hsubset).trans htail

end MeasureTheory.Measure

