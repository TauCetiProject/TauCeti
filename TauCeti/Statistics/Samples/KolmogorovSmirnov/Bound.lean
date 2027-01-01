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
import TauCeti.Statistics.Samples.Concentration
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# A bounded-differences bound for the Kolmogorov–Smirnov statistic

Changing one observation of a finite sample changes both the empirical distribution function and
the Kolmogorov–Smirnov statistic by at most the reciprocal of the sample size. McDiarmid's
inequality therefore gives concentration of the statistic about its mean. When the distribution
function is continuous, a grid of points at the levels `k / n` controls the statistic on the whole
line, which bounds its mean. Together these give a finite-sample tail bound for the statistic, of
the type studied by Dvoretzky, Kiefer and Wolfowitz; the constants here come from the method of
bounded differences and are not the sharp constants.

## Main results

In the namespace `MeasureTheory.Measure`:

* `integral_ksStatistic_le`: the expected Kolmogorov–Smirnov statistic of `n ≥ 1` i.i.d.
  observations from a measure with continuous distribution function is at most
  `√(log (2n + 2) / (2n)) + 1 / n`.
* `measure_ksStatistic_ge_le`: the statistic exceeds that bound by `t ≥ 0` or more,
  with probability
  at most `exp (-2 n t²)`.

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

private theorem integral_ksStatistic_le_of_two_le (P : Measure ℝ) [IsProbabilityMeasure P]
    (hF : Continuous (cdf P)) {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : Fin n → ℝ, ksStatistic P x ∂(Measure.pi fun _ : Fin n ↦ P)
      ≤ √(Real.log (2 * n + 2) / (2 * n)) + 1 / n := by
  classical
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
  have hcardle : ((Finset.Ioo 0 n).card : ℝ) ≤ n := by
    exact_mod_cast (show (Finset.Ioo 0 n).card ≤ n by simp)
  have hlog : Real.log (2 * ((Finset.Ioo 0 n).card : ℝ)) ≤ Real.log (2 * n + 2) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hS.card_pos) (by linarith)
  have hsqrt : √(2 * (1 / (4 * n : ℝ)) * Real.log (2 * ((Finset.Ioo 0 n).card : ℝ))) ≤
      √(Real.log (2 * n + 2) / (2 * n)) := by
    apply Real.sqrt_le_sqrt
    calc 2 * (1 / (4 * n : ℝ)) * Real.log (2 * ((Finset.Ioo 0 n).card : ℝ))
        = Real.log (2 * ((Finset.Ioo 0 n).card : ℝ)) / (2 * n) := by
          field_simp
          ring
      _ ≤ Real.log (2 * n + 2) / (2 * n) :=
          div_le_div_of_nonneg_right hlog (by positivity)
  exact hstep.trans (add_le_add (hmax.trans hsqrt) le_rfl)

/-- The expected Kolmogorov–Smirnov statistic of `n ≥ 1` independent observations from a
probability measure with continuous distribution function is at most
`√(log (2n + 2) / (2n)) + 1 / n`. -/
theorem integral_ksStatistic_le (P : Measure ℝ) [IsProbabilityMeasure P]
    (hF : Continuous (cdf P)) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, ksStatistic P x ∂(Measure.pi fun _ : Fin n ↦ P)
      ≤ √(Real.log (2 * n + 2) / (2 * n)) + 1 / n := by
  by_cases h2 : 2 ≤ n
  · exact integral_ksStatistic_le_of_two_le P hF h2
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

/-- **Bounded-differences Dvoretzky–Kiefer–Wolfowitz bound.** For `n ≥ 1` independent
observations from a probability measure with continuous distribution function and every
`t ≥ 0`, the Kolmogorov–Smirnov statistic is at least `√(log (2n + 2) / (2n)) + 1 / n + t`
with probability at most `exp (-2 n t²)`. -/
theorem measure_ksStatistic_ge_le (P : Measure ℝ) [IsProbabilityMeasure P]
    (hF : Continuous (cdf P)) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real
      {x | √(Real.log (2 * n + 2) / (2 * n)) + 1 / n + t ≤ ksStatistic P x}
      ≤ Real.exp (-2 * n * t ^ 2) := by
  let μ := Measure.pi fun _ : Fin n ↦ P
  have hmean := integral_ksStatistic_le P hF hn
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

