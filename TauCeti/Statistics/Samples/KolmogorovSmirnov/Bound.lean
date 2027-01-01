/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Samples.KolmogorovSmirnov.Basic
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.Moments.SubGaussian.Maximum
import Mathlib.Topology.Order.IntermediateValue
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

private theorem coe_sample_variance_proxy (n : ℕ) :
    (((n : ℝ≥0) * ((1 / (n : ℝ)).toNNReal / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / (4 * n) := by
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  field_simp
  ring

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

private theorem hasSubgaussianMGF_empiricalCdf (P : Measure ℝ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    HasSubgaussianMGF (fun x : Fin n → ℝ ↦ empiricalCdf x s - cdf P s)
      ((n : ℝ≥0) * ((1 / (n : ℝ)).toNNReal / 2) ^ 2)
      (Measure.pi fun _ : Fin n ↦ P) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
    (fun _ : Fin n ↦ P) (fun x : Fin n → ℝ ↦ empiricalCdf x s) (measurable_empiricalCdf s)
    (1 / n) (fun x i b ↦ by
      simpa only [Fintype.card_fin] using
        abs_empiricalCdf_update_sub_empiricalCdf_le x i b s)
  rwa [integral_empiricalCdf_pi] at h

private theorem exists_cdf_grid (P : Measure ℝ)
    (hF : Continuous (cdf P)) (n : ℕ) :
    ∃ q : ℕ → ℝ, ∀ k ∈ Finset.Ico 1 n, cdf P (q k) = (k : ℝ) / n := by
  classical
  have h : ∀ k : ℕ, ∃ y : ℝ, k ∈ Finset.Ico 1 n → cdf P y = (k : ℝ) / n := by
    intro k
    by_cases hk : k ∈ Finset.Ico 1 n
    · obtain ⟨hk1, hkn⟩ := Finset.mem_Ico.1 hk
      have hn : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkn)
      have h0 : 0 < (k : ℝ) / n := div_pos (by exact_mod_cast hk1) hn
      have h1 : (k : ℝ) / n < 1 := (div_lt_one hn).2 (by exact_mod_cast hkn)
      obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot P).eventually (gt_mem_nhds h0)).exists
      obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop P).eventually (lt_mem_nhds h1)).exists
      obtain ⟨y, hy⟩ := intermediate_value_univ a b hF ⟨ha.le, hb.le⟩
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ (hk h).elim⟩
  choose q hq using h
  exact ⟨q, hq⟩

private theorem abs_empiricalCdf_sub_cdf_le_of_left (P : Measure ℝ) {κ : Type*} [Fintype κ]
    (x : κ → ℝ) {s a δ m : ℝ} (hsa : s ≤ a) (ha : cdf P a = δ)
    (hm : |empiricalCdf x a - cdf P a| ≤ m) :
    |empiricalCdf x s - cdf P s| ≤ m + δ := by
  have hE := monotone_empiricalCdf x hsa
  have hF := monotone_cdf P hsa
  have h := (abs_le.1 hm).2
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hm
  rw [abs_le]
  constructor <;> linarith [empiricalCdf_nonneg x s, cdf_nonneg P s]

private theorem abs_empiricalCdf_sub_cdf_le_of_between (P : Measure ℝ) {κ : Type*} [Fintype κ]
    (x : κ → ℝ) {s a b δ m : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    (hab : cdf P b = cdf P a + δ)
    (hma : |empiricalCdf x a - cdf P a| ≤ m) (hmb : |empiricalCdf x b - cdf P b| ≤ m) :
    |empiricalCdf x s - cdf P s| ≤ m + δ := by
  have hE1 := monotone_empiricalCdf x has
  have hE2 := monotone_empiricalCdf x hsb
  have hF1 := monotone_cdf P has
  have hF2 := monotone_cdf P hsb
  have h1 := (abs_le.1 hma).1
  have h2 := (abs_le.1 hmb).2
  rw [abs_le]
  constructor <;> linarith

private theorem abs_empiricalCdf_sub_cdf_le_of_right (P : Measure ℝ) {κ : Type*} [Fintype κ]
    (x : κ → ℝ) {s a δ m : ℝ} (has : a ≤ s) (ha : cdf P a + δ = 1)
    (hm : |empiricalCdf x a - cdf P a| ≤ m) :
    |empiricalCdf x s - cdf P s| ≤ m + δ := by
  have hE := monotone_empiricalCdf x has
  have hF := monotone_cdf P has
  have h := (abs_le.1 hm).1
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hm
  rw [abs_le]
  constructor <;> linarith [empiricalCdf_le_one x s, cdf_le_one P s]

private theorem ksStatistic_le_sup'_grid (P : Measure ℝ)
    {n : ℕ} (q : ℕ → ℝ) (hq : ∀ k ∈ Finset.Ico 1 n, cdf P (q k) = (k : ℝ) / n)
    (hS : (Finset.Ico 1 n).Nonempty) (x : Fin n → ℝ) :
    ksStatistic P x ≤
      (Finset.Ico 1 n).sup' hS (fun k ↦ |empiricalCdf x (q k) - cdf P (q k)|) + 1 / n := by
  classical
  rw [ksStatistic_le_iff]
  intro s
  set S := Finset.Ico 1 n
  set M := S.sup' hS (fun k ↦ |empiricalCdf x (q k) - cdf P (q k)|)
  have hbound : ∀ k ∈ S, |empiricalCdf x (q k) - cdf P (q k)| ≤ M :=
    fun k hk ↦ Finset.le_sup' (fun k ↦ |empiricalCdf x (q k) - cdf P (q k)|) hk
  have h1 : 1 ∈ S := by
    obtain ⟨j, hj⟩ := hS
    obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.1 hj
    exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  let V := S.filter fun k ↦ q k ≤ s
  rcases V.eq_empty_or_nonempty with hV | hV
  · have hs : s ≤ q 1 := by
      by_contra h
      have hmem : 1 ∈ V := Finset.mem_filter.2 ⟨h1, (lt_of_not_ge h).le⟩
      simp [hV] at hmem
    have hfirst : cdf P (q 1) = 1 / n := by simpa using hq 1 h1
    exact abs_empiricalCdf_sub_cdf_le_of_left P x hs hfirst (hbound 1 h1)
  · set k := V.max' hV
    have hkV : k ∈ V := Finset.max'_mem V hV
    have hkS : k ∈ S := (Finset.mem_filter.1 hkV).1
    have hks : q k ≤ s := (Finset.mem_filter.1 hkV).2
    obtain ⟨_, hkn⟩ := Finset.mem_Ico.1 hkS
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    by_cases hnext : k + 1 < n
    · have hk' : k + 1 ∈ S := Finset.mem_Ico.2 ⟨by omega, hnext⟩
      have hs : s ≤ q (k + 1) := by
        by_contra h
        have hmem : k + 1 ∈ V := Finset.mem_filter.2 ⟨hk', (lt_of_not_ge h).le⟩
        have hle : k + 1 ≤ k := Finset.le_max' V (k + 1) hmem
        omega
      have hdiff : cdf P (q (k + 1)) = cdf P (q k) + 1 / n := by
        rw [hq _ hk', hq _ hkS]
        push_cast
        ring
      exact abs_empiricalCdf_sub_cdf_le_of_between P x hks hs hdiff
        (hbound k hkS) (hbound (k + 1) hk')
    · have hlast : k + 1 = n := by omega
      have hdiff : cdf P (q k) + 1 / n = 1 := by
        rw [hq _ hkS, ← add_div]
        have hk : (k : ℝ) + 1 = n := by exact_mod_cast hlast
        rw [hk, div_self hn0]
      exact abs_empiricalCdf_sub_cdf_le_of_right P x hks hdiff (hbound k hkS)

private theorem integral_ksStatistic_le_of_two_le (P : Measure ℝ) [IsProbabilityMeasure P]
    (hF : Continuous (cdf P)) {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : Fin n → ℝ, ksStatistic P x ∂(Measure.pi fun _ : Fin n ↦ P)
      ≤ √(Real.log (2 * n + 2) / (2 * n)) + 1 / n := by
  classical
  obtain ⟨q, hq⟩ := exists_cdf_grid P hF n
  have hS : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
  let μ := Measure.pi fun _ : Fin n ↦ P
  let M : (Fin n → ℝ) → ℝ := fun x ↦
    (Finset.Ico 1 n).sup' hS fun k ↦ |empiricalCdf x (q k) - cdf P (q k)|
  have hsub : ∀ k ∈ Finset.Ico 1 n,
      HasSubgaussianMGF (fun x : Fin n → ℝ ↦ empiricalCdf x (q k) - cdf P (q k))
        ((n : ℝ≥0) * ((1 / (n : ℝ)).toNNReal / 2) ^ 2) μ :=
    fun k _ ↦ hasSubgaussianMGF_empiricalCdf P (by omega) (q k)
  have hMint : Integrable M μ :=
    MeasureTheory.integrable_finset_sup' hS (f := fun k (x : Fin n → ℝ) ↦
      |empiricalCdf x (q k) - cdf P (q k)|) fun k hk ↦ (hsub k hk).integrable.abs
  have hD : Integrable (ksStatistic P : (Fin n → ℝ) → ℝ) μ := integrable_ksStatistic P μ
  have hstep : ∫ x, ksStatistic P x ∂μ ≤ ∫ x, M x ∂μ + 1 / n := by
    calc ∫ x, ksStatistic P x ∂μ
        ≤ ∫ x, (M x + 1 / (n : ℝ)) ∂μ :=
          integral_mono hD (hMint.add (integrable_const _))
            (fun x ↦ ksStatistic_le_sup'_grid P q hq hS x)
      _ = ∫ x, M x ∂μ + 1 / n := by
          rw [integral_add hMint (integrable_const _)]
          simp [μ]
  have hmax : ∫ x, M x ∂μ ≤
      √(2 * (1 / (4 * n : ℝ)) * Real.log (2 * ((Finset.Ico 1 n).card : ℝ))) := by
    have h := integral_sup'_abs_le_of_hasSubgaussianMGF hS hsub
    rwa [coe_sample_variance_proxy n] at h
  have hcardle : ((Finset.Ico 1 n).card : ℝ) ≤ n := by
    have : (Finset.Ico 1 n).card ≤ n := by simp
    exact_mod_cast this
  have hlog : Real.log (2 * ((Finset.Ico 1 n).card : ℝ)) ≤ Real.log (2 * n + 2) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hS.card_pos) (by linarith)
  have hsqrt : √(2 * (1 / (4 * n : ℝ)) * Real.log (2 * ((Finset.Ico 1 n).card : ℝ))) ≤
      √(Real.log (2 * n + 2) / (2 * n)) := by
    apply Real.sqrt_le_sqrt
    calc 2 * (1 / (4 * n : ℝ)) * Real.log (2 * ((Finset.Ico 1 n).card : ℝ))
        = Real.log (2 * ((Finset.Ico 1 n).card : ℝ)) / (2 * n) := by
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
  rw [coe_sample_variance_proxy n] at htail
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : -t ^ 2 / (2 * (1 / (4 * n : ℝ))) = -2 * n * t ^ 2 := by
    field_simp
    ring
  rw [hexp] at htail
  exact (measureReal_mono hsubset).trans htail

end MeasureTheory.Measure

