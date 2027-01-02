/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.Statistics.Minimax.LeCam

/-!
# Bounds for estimating a bounded mean

A randomized estimator of the mean of a law on `[-1, 1]` has worst-case mean squared
error at least `1 / (432 n)` from `n` independent observations. We apply Le Cam's method
to two Bernoulli laws and bound the relative entropy of the outputs by data processing.

Adapted from B. Braams, lean-CKSD (<https://github.com/bjbraams/lean-CKSD>),
`CKSD/Learning/Privacy/CentralLowerBounds.lean` (`exists_centralMeanRisk_ge`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set

open scoped ENNReal unitInterval

namespace TauCeti

/-- The zero estimator has squared error at most one for the mean of a law on `[-1, 1]`. -/
theorem ofReal_zero_sub_integral_sq_le_one {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (-1 : ℝ) 1)ᶜ = 0) :
    ENNReal.ofReal ((0 - ∫ x, x ∂P) ^ 2) ≤ 1 := by
  have hae : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.2 hP
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [zero_sub, neg_sq, sq_le_one_iff_abs_le_one]
  simpa using norm_integral_le_of_norm_le_const (f := fun x : ℝ ↦ x) (C := 1)
    (hae.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact abs_le.2 hx)

/-- If two probability laws on `[-1, 1]` induce observation laws of relative entropy at most
`α`, every measurable estimator has worst-case mean squared error at least the squared
half-difference of their means times `exp (-α) / 4`. -/
theorem le_iSup_boundedMeanRisk_of_klDiv {Z : Type*} [MeasurableSpace Z]
    (R : Measure ℝ → Measure Z) {est : Z → ℝ} (hest : Measurable est)
    (P₀ P₁ : Measure ℝ) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure (R P₀)] [IsProbabilityMeasure (R P₁)]
    (h₀ : P₀ (Icc (-1 : ℝ) 1)ᶜ = 0) (h₁ : P₁ (Icc (-1 : ℝ) 1)ᶜ = 0)
    {α : ℝ} (hα : 0 ≤ α) (hKL : klDiv (R P₀) (R P₁) ≤ ENNReal.ofReal α) :
    ENNReal.ofReal ((((∫ x, x ∂P₀) - ∫ x, x ∂P₁) / 2) ^ 2 * (Real.exp (-α) / 4)) ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ z, ENNReal.ofReal ((est z - ∫ x, x ∂P) ^ 2) ∂(R P) := by
  have hs : 2 * |((∫ x, x ∂P₀) - ∫ x, x ∂P₁) / 2| ≤ dist (∫ x, x ∂P₀) (∫ x, x ∂P₁) := by
    simp [Real.dist_eq, abs_div, mul_div_cancel₀]
  have hr (P : Measure ℝ) [IsProbabilityMeasure P] (hP : P (Icc (-1 : ℝ) 1)ᶜ = 0) :
      ∫⁻ z, ENNReal.ofReal (dist (est z) (∫ x, x ∂P) ^ 2) ∂(R P) ≤
      ⨆ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q ∧ Q (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ z, ENNReal.ofReal ((est z - ∫ x, x ∂Q) ^ 2) ∂(R Q) := by
    simp only [Real.dist_eq, sq_abs]
    exact le_iSup₂_of_le P ⟨inferInstance, hP⟩ le_rfl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((max_lintegral_dist_sq_ge_of_klDiv _ _
    hest (abs_nonneg _) hs hα hKL).trans (max_le (hr P₀ h₀) (hr P₁ h₁)))
  rw [sq_abs]
  gcongr
  exact le_max_left _ _

/-- Le Cam's two-point bound for a mechanism: if the laws of the release under the laws on `{0, 1}`
with means `p` and `q` have relative entropy at most `α`, the largest risk over the laws on
`[-1, 1]` is at least `((p - q) / 2)² exp (-α) / 4`. -/
theorem le_iSup_boundedMeanRisk_of_klDiv_le {n : ℕ} (M : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel M] {α : ℝ} (hα : 0 ≤ α) {p q : I}
    (hKL : klDiv (M ∘ₘ Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, p))
      (M ∘ₘ Measure.pi fun _ : Fin n ↦ Ber((1 : ℝ), 0, q)) ≤ ENNReal.ofReal α) :
    ENNReal.ofReal (((p - q : ℝ) / 2) ^ 2 * (Real.exp (-α) / 4)) ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ y, ENNReal.ofReal ((y - ∫ x, x ∂P) ^ 2) ∂(M ∘ₘ Measure.pi fun _ : Fin n ↦ P) := by
  have hs (r : I) : Ber((1 : ℝ), 0, r) (Icc (-1 : ℝ) 1)ᶜ = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl (by norm_num) (by norm_num)
  simpa only [integral_bernoulliMeasure, smul_eq_mul, mul_one, mul_zero, add_zero, id_eq] using
    le_iSup_boundedMeanRisk_of_klDiv (fun P ↦ M ∘ₘ Measure.pi fun _ : Fin n ↦ P)
      measurable_id _ _ (hs p) (hs q) hα hKL

/-- Every randomized estimator of the mean has worst-case mean squared error at least
`1 / (432 n)` over laws on `[-1, 1]`. -/
theorem one_div_le_iSup_boundedMeanRisk {n : ℕ} (M : Kernel (Fin n → ℝ) ℝ)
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
    apply klDiv_bernoulliMeasure_le_of_abs_sub_le <;>
      rw [hp, hq, abs_le] <;> constructor <;> nlinarith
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
    (le_iSup_boundedMeanRisk_of_klDiv_le M zero_le_one hKL)
  have he : 1 / 3 ≤ Real.exp (-1) := le_trans (by norm_num) Real.exp_neg_one_gt_d9.le
  calc 1 / (432 * n) = δ ^ 2 * (1 / 3 / 4) := by rw [hδsq]; field_simp; norm_num
    _ ≤ ((p - q : ℝ) / 2) ^ 2 * (Real.exp (-1) / 4) := by
      rw [hp, hq, show (1 / 2 + δ - (1 / 2 - δ)) / 2 = δ by ring]
      gcongr

end TauCeti
