/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Statistics.Learning.Privacy.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Laplace.Mixture
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Statistics.Learning.Privacy.Mechanisms
import TauCeti.Statistics.Minimax.LeCam

/-!
# The central minimax rate of a private mean

`TauCeti.centralMinimaxMeanRisk n ε` is the minimax mean squared error for the mean of a law on
`[-1, 1]` when a trusted curator sees all `n` observations: the estimate is the release of one
Markov kernel `(Fin n → ℝ) → ℝ` that is `ε`-differentially private. For `0 < ε ≤ 1` and `n ≥ 1` it
is of order `min (1, 1 / n + 1 / (n ε)²)`, so privacy costs the term `1 / (n ε)²` on top of the
parametric rate `1 / n`; under local privacy the rate is `min (1, 1 / (n ε²))`
(`TauCeti.privateMean_minimax_local`).

## Main results

* `TauCeti.ofReal_min_div_le_centralMinimaxMeanRisk`: for all `n` and `ε` the risk is at least
  `min (1, 1 / n + 1 / (n ε)²) / 864` (with `1 / 0 = 0`).
* `TauCeti.centralMinimaxMeanRisk_le_one`: for `ε ≥ 0` the risk is at most `1`.
* `TauCeti.centralMinimaxMeanRisk_le_ofReal_add`: for `n ≥ 1` and `ε > 0` the risk is at most
  `1 / n + 8 / (n ε)²`.
* `TauCeti.privateMean_minimax_central`: there are universal constants `0 < c ≤ C` such that for
  all `n ≥ 1` and `0 < ε ≤ 1` the risk lies between `c * min (1, 1 / n + 1 / (n ε)²)` and
  `C * min (1, 1 / n + 1 / (n ε)²)`.
* `TauCeti.centralMinimaxMeanRisk_le_iSup`: the largest risk of a fixed private mechanism bounds
  the minimax risk from above.
* `TauCeti.le_centralMinimaxMeanRisk`: a common lower bound on the largest risks of the private
  mechanisms bounds the minimax risk from below.

## Proof overview

Both parts of the lower bound use Le Cam's two-point method for laws on `{0, 1}`. For the term
`1 / n` the success probabilities are `1 / 2 ± δ` with `δ² = 1 / (36 n)`, and the relative entropy
of the releases is at most `1` by data processing. For the term `1 / (n ε)²` they are `0` and
`q = min (1, 1 / (n (e^ε - 1)))`. By group privacy the release law under the second is at most
`(1 + q (e^ε - 1))^n ≤ e` times the release law under the first, so the relative entropy is again
at most `1`. For `ε > 1` the term `1 / n` dominates.

For the upper bounds, the constant release `0` has risk at most `1`. The mean of the observations
clipped to `[-1, 1]` changes by at most `2 / n` when one observation changes, so releasing it with
Laplace noise of scale `2 / (n ε)` is private, with risk at most `1 / n + 8 / (n ε)²`.

## References

* C. Dwork and A. Roth, *The algorithmic foundations of differential privacy*, 2014, Thm 2.2, p. 20
  (group privacy) and Thm 3.6, p. 32 (the Laplace mechanism).

The statements and the proofs are adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), files `CKSD/Learning/Privacy/CentralLowerBounds.lean`
(`exists_centralMeanRisk_ge`) and `CKSD/Learning/Privacy/Mechanisms.lean` (the clipped mean with
Laplace noise). Here the private part of the lower bound also goes through relative entropy.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set

open scoped ENNReal unitInterval

namespace TauCeti

/-- The minimax mean squared error for the mean of a law on `[-1, 1]` over `ε`-differentially
private Markov kernels that release one real number from `n` independent observations. -/
def centralMinimaxMeanRisk (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (M : Kernel (Fin n → ℝ) ℝ)
    (_ : IsMarkovKernel M ∧ IsDifferentiallyPrivate (fun D ↦ M D) ε 0),
    ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
      ∫⁻ D, ∫⁻ y, ENNReal.ofReal ((y - ∫ x, x ∂P) ^ 2) ∂(M D) ∂(Measure.pi fun _ : Fin n ↦ P)

/-- The defining formula of `centralMinimaxMeanRisk`. -/
theorem centralMinimaxMeanRisk_def (n : ℕ) (ε : ℝ) :
    centralMinimaxMeanRisk n ε =
      ⨅ (M : Kernel (Fin n → ℝ) ℝ)
        (_ : IsMarkovKernel M ∧ IsDifferentiallyPrivate (fun D ↦ M D) ε 0),
        ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
          ∫⁻ D, ∫⁻ y, ENNReal.ofReal ((y - ∫ x, x ∂P) ^ 2) ∂(M D)
            ∂(Measure.pi fun _ : Fin n ↦ P) :=
  (rfl)

/-- For a fixed private mechanism, the supremum of the risk over all probability laws on
`[-1, 1]` bounds `centralMinimaxMeanRisk` from above. The risk is written as an integral against
the law of the release. -/
theorem centralMinimaxMeanRisk_le_iSup {n : ℕ} {ε : ℝ} (M : Kernel (Fin n → ℝ) ℝ)
    [hM : IsMarkovKernel M] (hdp : IsDifferentiallyPrivate (fun D ↦ M D) ε 0) :
    centralMinimaxMeanRisk n ε ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ y, ENNReal.ofReal ((y - ∫ x, x ∂P) ^ 2) ∂(M ∘ₘ Measure.pi fun _ : Fin n ↦ P) := by
  refine iInf₂_le_of_le M ⟨hM, hdp⟩ (iSup₂_mono fun P _ ↦ ?_)
  rw [Measure.lintegral_bind M.aemeasurable (by fun_prop)]

/-- A lower bound on the worst-case risk of every private mechanism, written as an integral
against the law of the release, is a lower bound on the central minimax risk. -/
theorem le_centralMinimaxMeanRisk {n : ℕ} {ε : ℝ} {b : ℝ≥0∞}
    (h : ∀ M : Kernel (Fin n → ℝ) ℝ, IsMarkovKernel M →
      IsDifferentiallyPrivate (fun D ↦ M D) ε 0 →
        b ≤ ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
          ∫⁻ y, ENNReal.ofReal ((y - ∫ x, x ∂P) ^ 2) ∂(M ∘ₘ Measure.pi fun _ : Fin n ↦ P)) :
    b ≤ centralMinimaxMeanRisk n ε := by
  refine le_iInf₂ fun M hM ↦ (h M hM.1 hM.2).trans (iSup₂_mono fun P _ ↦ ?_)
  rw [Measure.lintegral_bind M.aemeasurable (by fun_prop)]

/-! ### The lower bound -/

/-- Le Cam's two-point bound for a mechanism: if the laws of the release under the laws on `{0, 1}`
with means `p` and `q` have relative entropy at most `α`, the largest risk over the laws on
`[-1, 1]` is at least `((p - q) / 2)² exp (-α) / 4`. -/
private theorem ofReal_mul_exp_neg_le_iSup_of_klDiv_le {n : ℕ} (M : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel M] {α : ℝ} (hα : 0 ≤ α) {p q : I}
    (hKL : klDiv (M ∘ₘ Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, p))
      (M ∘ₘ Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)) ≤ ENNReal.ofReal α) :
    ENNReal.ofReal (((p - q : ℝ) / 2) ^ 2 * (Real.exp (-α) / 4)) ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ y, ENNReal.ofReal ((y - ∫ x, x ∂P) ^ 2) ∂(M ∘ₘ Measure.pi fun _ : Fin n ↦ P) := by
  have hs : 2 * |(p - q : ℝ) / 2| ≤
      dist (∫ x, x ∂Ber((1 : ℝ), 0, p)) (∫ x, x ∂Ber((1 : ℝ), 0, q)) := by
    simp [integral_bernoulliMeasure, Real.dist_eq, abs_div, mul_div_cancel₀]
  have hr (r : I) : ∫⁻ y, ENNReal.ofReal (dist (id y) (∫ x, x ∂Ber((1 : ℝ), 0, r)) ^ 2)
        ∂(M ∘ₘ Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, r)) ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ y, ENNReal.ofReal ((y - ∫ x, x ∂P) ^ 2) ∂(M ∘ₘ Measure.pi fun _ : Fin n ↦ P) := by
    simp only [Real.dist_eq, sq_abs, id_eq]
    exact le_iSup₂_of_le (Ber((1 : ℝ), 0, r))
      ⟨inferInstance, bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl
        (by norm_num) (by norm_num)⟩ le_rfl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((max_lintegral_dist_sq_ge_of_klDiv _ _
    measurable_id (abs_nonneg _) hs hα hKL).trans (max_le (hr p) (hr q)))
  rw [sq_abs]
  gcongr
  exact le_max_left _ _

/-- The part of the lower bound that holds without privacy: every mechanism has risk at least
`1 / (432 n)` for some law on `[-1, 1]`. -/
private theorem ofReal_one_div_le_iSup {n : ℕ} (M : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel M] :
    ENNReal.ofReal (1 / (432 * n)) ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ y, ENNReal.ofReal ((y - ∫ x, x ∂P) ^ 2) ∂(M ∘ₘ Measure.pi fun _ : Fin n ↦ P) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  -- the success probabilities are `1 / 2 ± δ` with `δ² = 1 / (36 n)`
  set δ : ℝ := 1 / (6 * √n)
  have hδ0 : 0 < δ := by positivity
  have hδsq : δ ^ 2 = 1 / (36 * n) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hδ : δ ≤ 1 / 6 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith [Real.one_le_sqrt.2 hn1]
  let p : I := ⟨1 / 2 + δ, by constructor <;> linarith⟩
  let q : I := ⟨1 / 2 - δ, by constructor <;> linarith⟩
  have hp : (p : ℝ) = 1 / 2 + δ := rfl
  have hq : (q : ℝ) = 1 / 2 - δ := rfl
  -- one observation has relative entropy at most `(6 δ)² = 1 / n`
  have hKL₁ : klDiv Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) ≤ ENNReal.ofReal ((6 * δ) ^ 2) := by
    suffices h : ∀ A, MeasurableSet A →
        |Ber((1 : ℝ), 0, p).real A - Ber((1 : ℝ), 0, q).real A| ≤
          6 * δ * Ber((1 : ℝ), 0, q).real A by
      simpa using Measure.klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le _ _ h
    classical
    intro A hA
    simp only [bernoulliMeasure_real_apply _ hA, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, hp, hq]
    split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith
  have hKL : klDiv (M ∘ₘ Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, p))
      (M ∘ₘ Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)) ≤ ENNReal.ofReal 1 := by
    refine (klDiv_comp_right_le _ _ M).trans ?_
    rw [Measure.klDiv_pi_const]
    refine (mul_le_mul_right hKL₁ _).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_pow, hδsq]
    congr 1
    field_simp
    norm_num
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_mul_exp_neg_le_iSup_of_klDiv_le M zero_le_one hKL)
  have he : 1 / 3 ≤ Real.exp (-1) := le_trans (by norm_num) Real.exp_neg_one_gt_d9.le
  calc 1 / (432 * n) = δ ^ 2 * (1 / 3 / 4) := by rw [hδsq]; field_simp; norm_num
    _ ≤ ((p - q : ℝ) / 2) ^ 2 * (Real.exp (-1) / 4) := by
      rw [hp, hq, show (1 / 2 + δ - (1 / 2 - δ)) / 2 = δ by ring]
      gcongr

/-- The private part of the lower bound: every `ε`-differentially private mechanism has risk at
least `min (1, 1 / (n (e^ε - 1)))² / 48` for some law on `[-1, 1]`. -/
private theorem ofReal_min_sq_div_le_iSup {n : ℕ} {ε : ℝ} (M : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel M] (hM : IsDifferentiallyPrivate (fun D ↦ M D) ε 0) :
    ENNReal.ofReal (min 1 (1 / (n * (Real.exp ε - 1))) ^ 2 / 48) ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ y, ENNReal.ofReal ((y - ∫ x, x ∂P) ^ 2) ∂(M ∘ₘ Measure.pi fun _ : Fin n ↦ P) := by
  have hε : 0 ≤ Real.exp ε - 1 := by
    simpa using hM.measureReal_le (D := 0) (D' := 0) (by simp) MeasurableSet.univ
  set q := min 1 (1 / (n * (Real.exp ε - 1)))
  have hq0 : 0 ≤ q := le_min zero_le_one (by positivity)
  have hq1 : q ≤ 1 := min_le_left _ _
  have hq : n * (q * (Real.exp ε - 1)) ≤ 1 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (by rw [one_div]; exact inv_mul_le_one)
  let p : I := ⟨q, hq0, hq1⟩
  -- the law of `n` zero observations is a Dirac law, so the release law is `M 0`
  have h0 : M ∘ₘ (Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, 0)) = M fun _ ↦ 0 := by
    simp only [bernoulliMeasure_zero, Measure.pi_dirac]
    exact Measure.dirac_bind M.measurable _
  -- group privacy bounds the density of the release law under `p` by `e`
  have hle : M ∘ₘ (Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, p)) ≤
      (Real.exp 1).toNNReal • M ∘ₘ (Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, 0)) := by
    have hb0 : (Ber((1 : ℝ), 0, p)).real {0} = 1 - q := by
      rw [bernoulliMeasure_real_apply_singleton_right _ one_ne_zero]
    have hbase : 0 ≤ 1 - q + Real.exp ε * q :=
      add_nonneg (sub_nonneg.2 hq1) (by positivity)
    rw [h0]
    refine (hM.comp_pi_le_smul _ 0).trans fun A ↦ ?_
    rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    gcongr
    rw [← ofReal_measureReal, ← ofReal_measureReal (s := {0}ᶜ),
      probReal_compl_eq_one_sub (measurableSet_singleton 0), hb0, sub_sub_cancel,
      ← ENNReal.ofReal_mul (Real.exp_pos ε).le, ← ENNReal.ofReal_add (sub_nonneg.2 hq1)
      (by positivity), ← ENNReal.ofReal_pow hbase, ← ENNReal.ofReal.eq_1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 - q + Real.exp ε * q) ^ n ≤ Real.exp (q * (Real.exp ε - 1)) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp (q * (Real.exp ε - 1))]
      _ = Real.exp (n * (q * (Real.exp ε - 1))) := (Real.exp_natCast_mul n _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 hq
  have hKL := klDiv_le_ofReal_log_of_le_smul hle
  rw [Real.coe_toNNReal _ (Real.exp_pos 1).le, Real.log_exp] at hKL
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_mul_exp_neg_le_iSup_of_klDiv_le M zero_le_one hKL)
  have he : 1 / 3 ≤ Real.exp (-1) := le_trans (by norm_num) Real.exp_neg_one_gt_d9.le
  rw [show (p : ℝ) = q from rfl, show ((0 : I) : ℝ) = 0 from rfl]
  nlinarith [sq_nonneg q]

/-- **The lower bound for the central minimax risk of a private mean.** For every number `n` of
observations and every `ε`, the minimax mean squared error is at least
`min (1, 1 / n + 1 / (n ε)²) / 864`, where `1 / 0 = 0`. -/
theorem ofReal_min_div_le_centralMinimaxMeanRisk (n : ℕ) (ε : ℝ) :
    ENNReal.ofReal (min 1 (1 / n + 1 / (n * ε) ^ 2) / 864) ≤ centralMinimaxMeanRisk n ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  refine le_centralMinimaxMeanRisk fun M _ hdp ↦ ?_
  by_cases h : 1 / (n * ε) ^ 2 ≤ 1 / (n : ℝ)
  · -- the term `1 / n` dominates
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_one_div_le_iSup M)
    calc min 1 (1 / n + 1 / (n * ε) ^ 2) / 864 ≤ ((1 / n + 1 / n) / 864 : ℝ) := by
          gcongr
          exact (min_le_right _ _).trans (by gcongr)
      _ = 1 / (432 * n) := by field_simp; norm_num
  · -- the privacy term dominates, which forces `0 < ε ≤ 1`
    push Not at h
    have hε : 0 ≤ ε := by
      simpa using hdp.measureReal_le (D := 0) (D' := 0) (by simp) MeasurableSet.univ
    have hε0 : 0 < ε := hε.lt_of_ne fun h0 ↦ by
      rw [← h0] at h
      simp at h
      linarith
    have hε1 : ε ≤ 1 := by
      by_contra! h1
      have := (one_div_lt_one_div (by positivity) (by positivity)).1 h
      nlinarith [mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < n)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_min_sq_div_le_iSup M hdp)
    -- `e^ε - 1 ≤ 2 ε`, so `min (1, 1 / (n (e^ε - 1)))` is at least half of `min (1, 1 / (n ε))`
    have he0 : 0 < Real.exp ε - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hε0)
    have he : Real.exp ε - 1 ≤ 2 * ε := by
      have := Real.abs_exp_sub_one_le (x := ε) (by rwa [abs_of_nonneg hε])
      rwa [abs_of_nonneg hε, abs_of_pos he0] at this
    have hhalf : min 1 (1 / (n * ε)) / 2 ≤ min 1 (1 / (n * (Real.exp ε - 1))) := by
      refine le_min (by linarith [min_le_left 1 (1 / (n * ε))]) ?_
      calc min 1 (1 / (n * ε)) / 2 ≤ 1 / (n * ε) / 2 := by gcongr; exact min_le_right _ _
        _ = 1 / (n * (2 * ε)) := by field_simp
        _ ≤ 1 / (n * (Real.exp ε - 1)) := by gcongr
    have hsq := pow_le_pow_left₀ (by positivity) hhalf 2
    have hx := sq_nonneg (1 / (n * ε))
    rw [← one_div_pow] at h ⊢
    rw [div_pow] at hsq
    refine le_trans ?_ (div_le_div_of_nonneg_right hsq (by norm_num))
    rcases le_total (1 / (n * ε)) 1 with h1 | h1
    · rw [min_eq_right h1]
      linarith [min_le_right (1 : ℝ) (1 / n + (1 / (n * ε)) ^ 2)]
    · rw [min_eq_left h1]
      linarith [min_le_left (1 : ℝ) (1 / n + (1 / (n * ε)) ^ 2)]

/-! ### The upper bounds -/

/-- For `ε ≥ 0` the central minimax risk of a private mean is at most `1`. -/
theorem centralMinimaxMeanRisk_le_one {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    centralMinimaxMeanRisk n ε ≤ 1 := by
  refine (centralMinimaxMeanRisk_le_iSup (Kernel.const _ (Measure.dirac 0))
    ((Measure.isDifferentiallyPrivate_const (X := ℝ) (Measure.dirac (0 : ℝ))).mono hε
      le_rfl)).trans (iSup₂_le fun P hP ↦ ?_)
  have := hP.1
  have hae : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.2 hP.2
  have hθ : |∫ x, x ∂P| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (f := fun x : ℝ ↦ x) (C := 1)
      (hae.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact abs_le.2 hx)
  rw [Measure.const_comp, measure_univ, one_smul, lintegral_dirac, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rwa [zero_sub, neg_sq, sq_le_one_iff_abs_le_one]

/-- The mean of `n` observations clipped to `[-1, 1]`. -/
private def clippedMean (n : ℕ) (D : Fin n → ℝ) : ℝ :=
  finiteMean ℝ fun i ↦ (projIcc (-1 : ℝ) 1 (by norm_num) (D i) : ℝ)

/-- Clipping to `[-1, 1]` is measurable. -/
private theorem measurable_projIcc_coe :
    Measurable fun x : ℝ ↦ (projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) :=
  (continuous_subtypeVal.comp continuous_projIcc).measurable

/-- The clipped mean is measurable. -/
private theorem measurable_clippedMean (n : ℕ) : Measurable (clippedMean n) :=
  continuous_finiteMean.measurable.comp
    (Measurable.of_eval fun i ↦ measurable_projIcc_coe.comp (measurable_pi_apply i))

/-- The clipped mean changes by at most `2 / n` when at most one observation changes. -/
private theorem abs_clippedMean_sub_le {n : ℕ} {D D' : Fin n → ℝ} (hD : hammingDist D D' ≤ 1) :
    |clippedMean n D - clippedMean n D'| ≤ 2 / n := by
  rw [clippedMean, clippedMean, finiteMean_eq_inv_smul_sum, finiteMean_eq_inv_smul_sum, ← smul_sub,
    ← Finset.sum_sub_distrib, smul_eq_mul, abs_mul, Fintype.card_fin, div_eq_inv_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  gcongr
  -- only the changed observation contributes to the sum, by at most `2`
  calc _ ≤ ∑ i, |(projIcc (-1 : ℝ) 1 (by norm_num) (D i) : ℝ) -
          projIcc (-1 : ℝ) 1 (by norm_num) (D' i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, if D i ≠ D' i then 2 else 0 := Finset.sum_le_sum fun i _ ↦ by
        split_ifs with h
        · have h1 := (projIcc (-1 : ℝ) 1 (by norm_num) (D i)).property
          have h2 := (projIcc (-1 : ℝ) 1 (by norm_num) (D' i)).property
          rw [abs_le]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        · simp [not_not.1 h]
    _ = hammingDist D D' * 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hammingDist]
    _ ≤ 2 := by
        have : (hammingDist D D' : ℝ) ≤ 1 := by exact_mod_cast hD
        linarith

/-- For `n ≥ 1` independent observations with law `P` on `[-1, 1]`, the clipped mean is square
integrable, has the mean of `P`, and has variance at most `1 / n`. -/
private theorem clippedMean_moments {n : ℕ} [Nonempty (Fin n)] (P : Measure ℝ)
    [IsProbabilityMeasure P] (hP : P (Icc (-1 : ℝ) 1)ᶜ = 0) :
    MemLp (clippedMean n) 2 (Measure.pi fun _ ↦ P) ∧
      ∫ D, clippedMean n D ∂(Measure.pi fun _ ↦ P) = ∫ x, x ∂P ∧
      variance (clippedMean n) (Measure.pi fun _ ↦ P) ≤ 1 / n := by
  have hI : ∀ᵐ x ∂P, (projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ae_of_all _ fun x ↦ (projIcc _ _ _ x).property
  have hmem := memLp_of_bounded hI measurable_projIcc_coe.aestronglyMeasurable 2
  refine ⟨hmem.finiteMean_pi, ?_, ?_⟩
  · have hae : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.2 hP
    refine (integral_finiteMean_pi (hmem.integrable one_le_two)).trans
      (integral_congr_ae (hae.mono fun x hx ↦ ?_))
    simp only [projIcc_of_mem _ hx]
  · refine (variance_finiteMean_pi hmem).trans_le ?_
    have hv := variance_le_sq_of_bounded hI measurable_projIcc_coe.aemeasurable
    rw [Fintype.card_fin, one_div]
    exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- **The upper bound for the central minimax risk of a private mean.** For `n ≥ 1` and `ε > 0`,
the minimax mean squared error is at most `1 / n + 8 / (n ε)²`. -/
theorem centralMinimaxMeanRisk_le_ofReal_add {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    centralMinimaxMeanRisk n ε ≤ ENNReal.ofReal (1 / n + 8 / (n * ε) ^ 2) := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : 0 < 2 / (n * ε) := by positivity
  let L := (Probability.laplaceMeasure 0 (2 / (n * ε))).additiveWalk
  have := Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hL : ∀ x, L x = Probability.laplaceMeasure x (2 / (n * ε)) :=
    Probability.additiveWalk_laplaceMeasure_zero_apply _
  have hf := measurable_clippedMean n
  have hpriv : IsDifferentiallyPrivate (fun D ↦ L.comap (clippedMean n) hf D) ε 0 := by
    simp only [Kernel.comap_apply, hL]
    refine isDifferentiallyPrivate_laplaceMeasure_of_le _ fun D D' hD ↦ ?_
    rw [div_le_iff₀ hb]
    exact (abs_clippedMean_sub_le hD).trans_eq (by field_simp)
  refine (centralMinimaxMeanRisk_le_iSup _ hpriv).trans (iSup₂_le fun P hP ↦ ?_)
  have := hP.1
  obtain ⟨hmem, hmean, hvar⟩ := clippedMean_moments (n := n) P hP.2
  -- the release law is the mixture of Laplace laws over the law `ν` of the clipped mean
  set ν := (Measure.pi fun _ : Fin n ↦ P).map (clippedMean n)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hν : MemLp id 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).2 hmem
  have hLν := Probability.memLp_two_id_laplaceMeasure_comp hν hL
  have h := ofReal_variance hLν
  simp only [evariance_eq_lintegral_ofReal, id_eq,
    Probability.integral_id_laplaceMeasure_comp hb hL (hLν.integrable one_le_two)] at h
  rw [integral_map hf.aemeasurable (f := fun y ↦ y) aestronglyMeasurable_id, hmean,
    Probability.variance_id_laplaceMeasure_comp hν hb hL,
    variance_map aemeasurable_id hf.aemeasurable, Function.id_comp] at h
  have hcomp : L.comap (clippedMean n) hf ∘ₘ Measure.pi (fun _ : Fin n ↦ P) = L ∘ₘ ν :=
    (Measure.bind_map hf.aemeasurable L.aemeasurable).symm
  rw [hcomp, ← h]
  refine ENNReal.ofReal_le_ofReal ((add_le_add_left hvar _).trans_eq ?_)
  rw [div_pow]
  ring

/-- **The central minimax rate of a private mean.** For `0 < ε ≤ 1` and `n ≥ 1`, the minimax mean
squared error for the mean of a law on `[-1, 1]` over `ε`-differentially private releases of `n`
observations is of order `min (1, 1 / n + 1 / (n ε)²)`, with positive universal constants. -/
theorem privateMean_minimax_central : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ ε : ℝ,
    0 < ε → ε ≤ 1 →
    ENNReal.ofReal (c * min 1 (1 / n + 1 / (n * ε) ^ 2)) ≤ centralMinimaxMeanRisk n ε ∧
    centralMinimaxMeanRisk n ε ≤ ENNReal.ofReal (C * min 1 (1 / n + 1 / (n * ε) ^ 2)) := by
  refine ⟨1 / 864, 8, by norm_num, by norm_num, fun n hn ε hε _ ↦ ⟨?_, ?_⟩⟩
  · rw [one_div_mul_eq_div]
    exact ofReal_min_div_le_centralMinimaxMeanRisk n ε
  rw [mul_min_of_nonneg _ _ (by norm_num), ENNReal.ofReal_min]
  refine le_min ((centralMinimaxMeanRisk_le_one hε.le).trans ?_)
    ((centralMinimaxMeanRisk_le_ofReal_add hn hε).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have : 0 ≤ 1 / (n : ℝ) := by positivity
    rw [mul_add, mul_one_div 8 (((n : ℝ) * ε) ^ 2)]
    linarith

end TauCeti
