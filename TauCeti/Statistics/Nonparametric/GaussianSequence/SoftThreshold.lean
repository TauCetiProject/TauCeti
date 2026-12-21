/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Soft thresholding and its Gaussian risk

Soft thresholding at level `λ` is `η_λ(y) = sign y · (|y| - λ)₊`; its one-coordinate risk is
`r(λ, θ) = E (η_λ(θ + Z) - θ)²` for `Z ~ N(0, 1)` (Johnstone, *Gaussian Estimation: Sequence and
Wavelet Models*, §8.2).

## Main definitions

* `TauCeti.softThreshold λ y`: soft thresholding `sign y · max (|y| - λ) 0`.
* `TauCeti.softThresholdVec λ y`: coordinatewise soft thresholding of a Euclidean vector.
* `TauCeti.softThresholdRisk λ θ`: the risk `∫ (η_λ(θ + z) - θ)² dΦ(z)`.

## Main results

* `TauCeti.eq_softThreshold_iff`: for `λ ≥ 0`, `b = η_λ(z)` iff `z - b` is a subgradient of
  `λ |·|` at `b`.
* `TauCeti.softThresholdRisk_zero_le`: `r(λ, 0) ≤ e^{-λ²/2}` for `λ ≥ 0` (Johnstone, (8.7)).
* `TauCeti.softThresholdRisk_le_one_add_sq`: `r(λ, θ) ≤ 1 + λ²` for `λ ≥ 0`.
* `TauCeti.hasDerivAt_softThresholdRisk_sub_sq`: for `λ ≥ 0`,
  `∂/∂θ (r(λ, θ) - θ²) = -2θ P(|θ + Z| > λ)` (Johnstone, (8.5)).
* `TauCeti.softThresholdRisk_le_add_sq`: `r(λ, θ) ≤ r(λ, 0) + θ²`.
* `TauCeti.softThresholdRisk_le`: the two forms of the risk bound of Johnstone, Lemma 8.3 and
  (8.12).
* `TauCeti.integral_softThreshold_sub_sq_gaussianReal`: the risk of thresholding `N(m, σ²)` at
  level `σ λ` is `σ² r(λ, m / σ)`.
* `TauCeti.soft_threshold_oracle`: the oracle inequality at `λ = σ √(2 log n)` in the finite
  Gaussian sequence model (Johnstone, Proposition 8.8).

The bound `|y - η_λ(y)| ≤ |λ|` and the integrability of the squared error follow
`CKSD.abs_softThreshold_sub_le` and `CKSD.lintegral_softThreshold_sub_sq_le` of the
project `lean-CKSD` (`https://github.com/bjbraams/lean-CKSD`), file
`CKSD/Nonparametric/HighDimensional/SparseMinimax.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TauCeti

/-! ### Soft thresholding -/

/-- **Soft thresholding** at level `λ`: `η_λ(y) = sign y · (|y| - λ)₊`. -/
def softThreshold (lam y : ℝ) : ℝ := Real.sign y * max (|y| - lam) 0

/-- The defining formula of soft thresholding. -/
theorem softThreshold_def (lam y : ℝ) : softThreshold lam y = Real.sign y * max (|y| - lam) 0 :=
  (rfl)

/-- Soft thresholding is `y - λ` at and above `λ ≥ 0`. -/
theorem softThreshold_of_le {lam y : ℝ} (hlam : 0 ≤ lam) (h : lam ≤ y) :
    softThreshold lam y = y - lam := by
  rcases h.eq_or_lt with rfl | h'
  · simp [softThreshold_def, abs_of_nonneg hlam]
  rw [softThreshold_def, Real.sign_of_pos (hlam.trans_lt h'), abs_of_pos (hlam.trans_lt h'),
    max_eq_left (by linarith), one_mul]

/-- Soft thresholding is `y + λ` at and below `-λ ≤ 0`. -/
theorem softThreshold_of_le_neg {lam y : ℝ} (hlam : 0 ≤ lam) (h : y ≤ -lam) :
    softThreshold lam y = y + lam := by
  rcases h.eq_or_lt with rfl | h'
  · simp [softThreshold_def, abs_of_nonneg hlam]
  rw [softThreshold_def, Real.sign_of_neg (by linarith), abs_of_neg (by linarith),
    max_eq_left (by linarith)]
  ring

/-- Soft thresholding vanishes on `[-λ, λ]`. -/
theorem softThreshold_of_abs_le {lam y : ℝ} (h : |y| ≤ lam) : softThreshold lam y = 0 := by
  rw [softThreshold_def, max_eq_right (by linarith), mul_zero]

/-- Soft thresholding at level `0` is the identity. -/
@[simp]
theorem softThreshold_zero_left (y : ℝ) : softThreshold 0 y = y := by
  rcases le_total 0 y with h | h
  · rw [softThreshold_of_le le_rfl h, sub_zero]
  · rw [softThreshold_of_le_neg le_rfl (by simpa using h), add_zero]

/-- Soft thresholding vanishes at zero for every level. -/
@[simp]
theorem softThreshold_zero_right (lam : ℝ) : softThreshold lam 0 = 0 := by
  simp [softThreshold_def]

/-- Soft thresholding is odd. -/
@[simp]
theorem softThreshold_neg (lam y : ℝ) : softThreshold lam (-y) = -softThreshold lam y := by
  rw [softThreshold_def, softThreshold_def, Real.sign_neg, abs_neg, neg_mul]

/-- Soft thresholding is positively homogeneous in the level and the argument jointly. -/
theorem softThreshold_mul {c : ℝ} (hc : 0 ≤ c) (lam y : ℝ) :
    softThreshold (c * lam) (c * y) = c * softThreshold lam y := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [softThreshold_def]
  have hs : Real.sign (c * y) = Real.sign y := by
    rcases lt_trichotomy y 0 with h | rfl | h
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc h), Real.sign_of_neg h]
    · simp
    · rw [Real.sign_of_pos (mul_pos hc h), Real.sign_of_pos h]
  rw [softThreshold_def, softThreshold_def, hs, abs_mul, abs_of_pos hc, ← mul_sub,
    show max (c * (|y| - lam)) 0 = c * max (|y| - lam) 0 by
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero]]
  ring

/-- Soft thresholding is measurable. -/
@[fun_prop]
theorem measurable_softThreshold (lam : ℝ) : Measurable (softThreshold lam) := by
  unfold softThreshold
  exact measurable_real_sign.mul (by fun_prop)

/-- At a level `λ ≤ 0`, soft thresholding moves every nonzero point away from `0` by `|λ|`:
`η_λ(y) = y - λ sign y`. -/
theorem softThreshold_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (y : ℝ) :
    softThreshold lam y = y - lam * Real.sign y := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [softThreshold_def, Real.sign_of_neg h, abs_of_neg h, max_eq_left (by linarith)]
    ring
  · simp [softThreshold_def]
  · rw [softThreshold_def, Real.sign_of_pos h, abs_of_pos h, max_eq_left (by linarith)]
    ring

/-- The part `y - η_λ(y)` removed by soft thresholding is at most `|λ|` in absolute value. -/
theorem abs_sub_softThreshold_le (lam y : ℝ) : |y - softThreshold lam y| ≤ |lam| := by
  rcases le_total lam 0 with hlam | hlam
  · rw [softThreshold_of_nonpos hlam, sub_sub_cancel, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sign_le_one y)
  rw [abs_of_nonneg hlam]
  rcases le_total lam y with h | h
  · rw [softThreshold_of_le hlam h, sub_sub_cancel, abs_of_nonneg hlam]
  rcases le_total y (-lam) with h' | h'
  · rw [softThreshold_of_le_neg hlam h', sub_add_cancel_left, abs_neg, abs_of_nonneg hlam]
  · rw [softThreshold_of_abs_le (abs_le.2 ⟨h', h⟩), sub_zero]
    exact abs_le.2 ⟨h', h⟩

/-- The squared part removed by soft thresholding is bounded by the squared level. -/
theorem sub_softThreshold_sq_le (lam y : ℝ) : (y - softThreshold lam y) ^ 2 ≤ lam ^ 2 := by
  rw [← sq_abs, ← sq_abs lam]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_softThreshold_le lam y) 2

/-- For a nonnegative level, the part removed by soft thresholding is clamping to `[-λ, λ]`. -/
theorem sub_softThreshold_eq_max_min {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) :
    y - softThreshold lam y = max (-lam) (min lam y) := by
  rcases le_total lam y with h | h
  · rw [softThreshold_of_le hlam h, min_eq_left h, max_eq_right (by linarith)]
    ring
  rcases le_total y (-lam) with h' | h'
  · rw [softThreshold_of_le_neg hlam h', min_eq_right h, max_eq_left h']
    ring
  · rw [softThreshold_of_abs_le (abs_le.2 ⟨h', h⟩), min_eq_right h, max_eq_right h', sub_zero]

/-- For a nonnegative level, soft thresholding is continuous. -/
@[fun_prop]
theorem continuous_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (softThreshold lam) := by
  have h (y : ℝ) : softThreshold lam y = y - max (-lam) (min lam y) := by
    rw [← sub_softThreshold_eq_max_min hlam]
    ring
  simp_rw [funext h]
  fun_prop

/-- For `λ ≥ 0`, the part `y - η_λ(y)` removed by soft thresholding is monotone in `y`. -/
theorem monotone_sub_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) :
    Monotone fun y ↦ y - softThreshold lam y := by
  intro y y' hy
  simp only [sub_softThreshold_eq_max_min hlam]
  exact max_le_max le_rfl (min_le_min le_rfl hy)

/-- For `λ ≥ 0`, `b = η_λ(z)` iff `z - b` is a subgradient of `λ |·|` at `b`: `z - b = λ sign b`
when `b ≠ 0`, and `|z - b| ≤ λ` when `b = 0`. This is the subgradient (first-order optimality)
condition of the strictly convex problem `b ↦ b² / 2 - z b + λ |b|`. -/
theorem eq_softThreshold_iff {lam z b : ℝ} (hlam : 0 ≤ lam) :
    b = softThreshold lam z ↔
      (b ≠ 0 → z - b = lam * Real.sign b) ∧ (b = 0 → |z - b| ≤ lam) := by
  constructor
  · rintro rfl
    rcases lt_or_ge lam z with h | h
    · rw [softThreshold_of_le hlam h.le, Real.sign_of_pos (sub_pos.2 h)]
      exact ⟨fun _ ↦ by ring, fun h0 ↦ absurd h0 (sub_pos.2 h).ne'⟩
    rcases lt_or_ge z (-lam) with h' | h'
    · rw [softThreshold_of_le_neg hlam h'.le, Real.sign_of_neg (by linarith)]
      exact ⟨fun _ ↦ by ring, fun h0 ↦ absurd h0 (by linarith)⟩
    · rw [softThreshold_of_abs_le (abs_le.2 ⟨h', h⟩), sub_zero]
      exact ⟨fun h0 ↦ absurd rfl h0, fun _ ↦ abs_le.2 ⟨h', h⟩⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hz := h1 hb.ne
      rw [Real.sign_of_neg hb] at hz
      rw [softThreshold_of_le_neg hlam (by linarith)]
      linarith
    · rw [softThreshold_of_abs_le (by simpa using h2 rfl)]
    · have hz := h1 hb.ne'
      rw [Real.sign_of_pos hb] at hz
      rw [softThreshold_of_le hlam (by linarith)]
      linarith

/-! ### Vector soft thresholding -/

/-- **Vector soft thresholding**: soft thresholding of each coordinate at level `l`. -/
def softThresholdVec {ι : Type*} (l : ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ softThreshold l (y j))

@[simp]
theorem softThresholdVec_apply {ι : Type*} (l : ℝ) (y : EuclideanSpace ℝ ι) (j : ι) :
    softThresholdVec l y j = softThreshold l (y j) := by
  simp only [softThresholdVec, PiLp.toLp_apply]

/-- Coordinatewise soft thresholding is measurable at every threshold. -/
@[fun_prop]
theorem measurable_softThresholdVec {ι : Type*} (l : ℝ) :
    Measurable (softThresholdVec (ι := ι) l) := by
  exact (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun j ↦ (measurable_softThreshold l).comp (by fun_prop))

/-- Coordinatewise soft thresholding is continuous at nonnegative thresholds. -/
@[fun_prop]
theorem continuous_softThresholdVec {ι : Type*} {l : ℝ} (hl : 0 ≤ l) :
    Continuous (softThresholdVec (ι := ι) l) := by
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (continuous_softThreshold hl).comp (PiLp.continuous_apply 2 _ j))

/-! ### The risk -/

/-- The one-coordinate **risk of soft thresholding**: `r(λ, θ) = E (η_λ(θ + Z) - θ)²` for a
standard Gaussian `Z`. -/
def softThresholdRisk (lam θ : ℝ) : ℝ :=
  ∫ z, (softThreshold lam (θ + z) - θ) ^ 2 ∂gaussianReal 0 1

/-- The defining formula of the soft-thresholding risk. -/
theorem softThresholdRisk_def (lam θ : ℝ) :
    softThresholdRisk lam θ = ∫ z, (softThreshold lam (θ + z) - θ) ^ 2 ∂gaussianReal 0 1 :=
  (rfl)

/-- The squared-error risk of soft thresholding is nonnegative. -/
theorem softThresholdRisk_nonneg (lam θ : ℝ) : 0 ≤ softThresholdRisk lam θ := by
  rw [softThresholdRisk_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- At level `0` soft thresholding is the identity, with risk `1`. -/
@[simp]
theorem softThresholdRisk_zero_left (θ : ℝ) : softThresholdRisk 0 θ = 1 := by
  simp [softThresholdRisk_def, Probability.integral_sq_gaussianReal]

/-- The squared error `(η_λ(a + z) - b)²` of soft thresholding is integrable under every real
Gaussian law. -/
theorem integrable_softThreshold_add_sub_sq (lam a b μ : ℝ) (v : ℝ≥0) :
    Integrable (fun z ↦ (softThreshold lam (a + z) - b) ^ 2) (gaussianReal μ v) := by
  have hq : Integrable (fun z ↦ (a + z - b) ^ 2) (gaussianReal μ v) := by
    refine (((TauCeti.integrable_pow_gaussianReal μ v 2).add
      ((TauCeti.integrable_pow_gaussianReal μ v 1).const_mul (2 * (a - b)))).add
        (integrable_const ((a - b) ^ 2))).congr (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply]
    ring
  refine ((hq.const_mul 2).add (integrable_const (2 * lam ^ 2))).mono'
    (by fun_prop : Measurable fun z ↦ (softThreshold lam (a + z) - b) ^ 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have h2 := sub_softThreshold_sq_le lam (a + z)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (a + z - b + (a + z - softThreshold lam (a + z)))]

/-- **The risk bound `1 + λ²`**: for `λ ≥ 0`, `r(λ, θ) ≤ 1 + λ²`. The error is `Z - c(θ + Z)` with
`c = id - η_λ` monotone and bounded by `λ`, and `E [Z (c(θ + Z) - c(θ))] ≥ 0`. -/
theorem softThresholdRisk_le_one_add_sq {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    softThresholdRisk lam θ ≤ 1 + lam ^ 2 := by
  set c : ℝ → ℝ := fun y ↦ y - softThreshold lam y
  have hpt (z : ℝ) : (softThreshold lam (θ + z) - θ) ^ 2 ≤ z ^ 2 - 2 * c θ * z + lam ^ 2 := by
    have hc : c (θ + z) ^ 2 ≤ lam ^ 2 := sub_softThreshold_sq_le lam (θ + z)
    have hmono : 0 ≤ z * (c (θ + z) - c θ) := by
      rcases le_total 0 z with h | h
      · exact mul_nonneg h (sub_nonneg.2 (monotone_sub_softThreshold hlam (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos h
          (sub_nonpos.2 (monotone_sub_softThreshold hlam (by linarith)))
    have he : softThreshold lam (θ + z) - θ = z - c (θ + z) := by simp only [c]; ring
    rw [he]
    nlinarith
  have hz := TauCeti.integrable_pow_gaussianReal 0 1 2
  have h1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  calc softThresholdRisk lam θ ≤ ∫ z, z ^ 2 - 2 * c θ * z + lam ^ 2 ∂gaussianReal 0 1 :=
        integral_mono (integrable_softThreshold_add_sub_sq lam θ θ 0 1)
          ((hz.sub (h1.const_mul _)).add (integrable_const _)) hpt
    _ = 1 + lam ^ 2 := by
        rw [integral_add (f := fun z ↦ z ^ 2 - 2 * c θ * z) (hz.sub (h1.const_mul _))
          (integrable_const _),
          integral_sub hz (h1.const_mul _), integral_const_mul, integral_id_gaussianReal,
          Probability.integral_sq_gaussianReal]
        simp

/-- The pointwise bound behind the risk at zero: for `λ ≥ 0`,
`φ(z) η_λ(z)² ≤ e^{-λ²/2} ((z - λ)₊² φ(z - λ) + (z + λ)₋² φ(z + λ))`, where
`(z + λ)₋ = min (z + λ) 0`. -/
theorem gaussianPDFReal_mul_softThreshold_sq_le {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    gaussianPDFReal 0 1 z * softThreshold lam z ^ 2 ≤ Real.exp (-lam ^ 2 / 2) *
      (max (z - lam) 0 ^ 2 * gaussianPDFReal 0 1 (z - lam) +
        min (z + lam) 0 ^ 2 * gaussianPDFReal 0 1 (z + lam)) := by
  have hp (x : ℝ) : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  have gaussianPDFReal_add_le_exp_mul {a b : ℝ} (h : 0 ≤ a * b) :
      gaussianPDFReal 0 1 (a + b) ≤ Real.exp (-a ^ 2 / 2) * gaussianPDFReal 0 1 b := by
    rw [Probability.gaussianPDFReal_zero_one, Probability.gaussianPDFReal_zero_one,
      mul_left_comm, ← Real.exp_add]
    gcongr
    nlinarith
  rcases le_total lam z with hz | hz
  · have e := gaussianPDFReal_add_le_exp_mul (a := lam) (b := z - lam)
      (mul_nonneg hlam (by linarith))
    rw [add_sub_cancel] at e
    rw [softThreshold_of_le hlam hz, max_eq_left (sub_nonneg.2 hz),
      min_eq_right (by linarith : 0 ≤ z + lam)]
    nlinarith [sq_nonneg (z - lam), hp (z - lam), Real.exp_pos (-lam ^ 2 / 2)]
  rcases le_total z (-lam) with hz' | hz'
  · have e := gaussianPDFReal_add_le_exp_mul (a := -lam) (b := z + lam)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    rw [show -lam + (z + lam) = z by ring, neg_sq] at e
    rw [softThreshold_of_le_neg hlam hz', max_eq_right (by linarith : z - lam ≤ 0),
      min_eq_left (by linarith : z + lam ≤ 0)]
    nlinarith [sq_nonneg (z + lam), hp (z + lam), Real.exp_pos (-lam ^ 2 / 2)]
  · rw [softThreshold_of_abs_le (abs_le.2 ⟨hz', hz⟩), zero_pow two_ne_zero, mul_zero]
    have := hp (z - lam)
    have := hp (z + lam)
    positivity

/-- **The risk at zero** (Johnstone, (8.7)): for `λ ≥ 0`, `r(λ, 0) ≤ e^{-λ²/2}`. Each tail is
`∫_0^∞ u² φ(λ + u) du`, and `φ(λ + u) ≤ e^{-λ²/2} φ(u)` for `u ≥ 0`. -/
theorem softThresholdRisk_zero_le {lam : ℝ} (hlam : 0 ≤ lam) :
    softThresholdRisk lam 0 ≤ Real.exp (-lam ^ 2 / 2) := by
  set p := gaussianPDFReal 0 1
  have hsq : Integrable (fun u ↦ p u * u ^ 2) := by
    simpa [smul_eq_mul] using
      (Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero).1 (TauCeti.integrable_pow_gaussianReal 0 1 2)
  have hpos : Integrable (fun u ↦ max u 0 ^ 2 * p u) :=
    hsq.mono' (by fun_prop) (ae_of_all _ fun u ↦ by
      have hp := gaussianPDFReal_nonneg 0 1 u
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
      rcases le_total u 0 with h | h
      · rw [max_eq_right h, zero_pow two_ne_zero, zero_mul]
        positivity
      · rw [max_eq_left h, mul_comm])
  have hneg : Integrable (fun u ↦ min u 0 ^ 2 * p u) :=
    hsq.mono' (by fun_prop) (ae_of_all _ fun u ↦ by
      have hp := gaussianPDFReal_nonneg 0 1 u
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
      rcases le_total u 0 with h | h
      · rw [min_eq_left h, mul_comm]
      · rw [min_eq_right h, zero_pow two_ne_zero, zero_mul]
        positivity)
  set h : ℝ → ℝ := fun z ↦ max (z - lam) 0 ^ 2 * p (z - lam) + min (z + lam) 0 ^ 2 * p (z + lam)
  have hh : Integrable h := (hpos.comp_sub_right lam).add (hneg.comp_add_right lam)
  have hint : ∫ z, h z = 1 := by
    rw [integral_add (hpos.comp_sub_right lam) (hneg.comp_add_right lam),
      integral_sub_right_eq_self (fun z ↦ max z 0 ^ 2 * p z),
      integral_add_right_eq_self (fun z ↦ min z 0 ^ 2 * p z), ← integral_add hpos hneg]
    have : ∫ u, u ^ 2 ∂gaussianReal 0 1 = 1 := by simp [Probability.integral_sq_gaussianReal]
    rw [← this, integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    rcases le_total u 0 with hu | hu <;> simp [hu, smul_eq_mul, p, mul_comm]
  have hpt (z : ℝ) : p z * softThreshold lam z ^ 2 ≤ Real.exp (-lam ^ 2 / 2) * h z :=
    gaussianPDFReal_mul_softThreshold_sq_le hlam z
  calc softThresholdRisk lam 0 = ∫ z, p z * softThreshold lam z ^ 2 := by
        simp [softThresholdRisk_def, integral_gaussianReal_eq_integral_smul one_ne_zero, p]
    _ ≤ ∫ z, Real.exp (-lam ^ 2 / 2) * h z :=
        integral_mono_of_nonneg (ae_of_all _ fun z ↦ by
          have := gaussianPDFReal_nonneg 0 1 z
          positivity) (hh.const_mul _) (ae_of_all _ hpt)
    _ = Real.exp (-lam ^ 2 / 2) := by rw [integral_const_mul, hint, mul_one]

/-- The risk minus `θ²` as two Gaussian tail integrals: for `λ ≥ 0`,
`r(λ, θ) - θ² = ∫_{λ - θ}^∞ φ(z) ((z - λ)² - θ²) dz + ∫_{λ + θ}^∞ φ(z) ((z - λ)² - θ²) dz`, the two
tails being the events `θ + Z > λ` and `θ + Z < -λ`. -/
theorem softThresholdRisk_sub_sq_eq {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    softThresholdRisk lam θ - θ ^ 2 =
      (∫ z in Ioi (lam - θ), gaussianPDFReal 0 1 z * ((z - lam) ^ 2 - θ ^ 2)) +
        ∫ z in Ioi (lam + θ), gaussianPDFReal 0 1 z * ((z - lam) ^ 2 - θ ^ 2) := by
  set p := gaussianPDFReal 0 1
  set g : ℝ → ℝ := fun z ↦ p z * ((z - lam) ^ 2 - θ ^ 2)
  have hg : Integrable g := by
    have h2 : Integrable (fun z ↦ (z - lam) ^ 2 - θ ^ 2) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 2).sub (memLp_const lam)).integrable_sq.sub (integrable_const _)
    simpa [smul_eq_mul] using
      (Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1 h2
  have hpt (z : ℝ) : p z * ((softThreshold lam (θ + z) - θ) ^ 2 - θ ^ 2) =
      (Ioi (lam - θ)).indicator g z + (Ioi (lam + θ)).indicator g (-z) := by
    have hp : p (-z) = p z := Probability.gaussianPDFReal_zero_neg 1 z
    by_cases h1 : lam - θ < z
    · have h2 : ¬ lam + θ < -z := fun h ↦ by linarith
      rw [indicator_of_mem h1, indicator_of_notMem h2, softThreshold_of_le hlam (by linarith)]
      ring
    by_cases h2 : lam + θ < -z
    · rw [indicator_of_notMem h1, indicator_of_mem h2, softThreshold_of_le_neg hlam (by linarith)]
      simp only [g, hp]
      ring
    · rw [indicator_of_notMem h1, indicator_of_notMem h2, softThreshold_of_abs_le
        (abs_le.2 ⟨by linarith [not_lt.1 h2], by linarith [not_lt.1 h1]⟩)]
      ring
  have hrisk : Integrable (fun z ↦ p z * (softThreshold lam (θ + z) - θ) ^ 2) := by
    simpa [smul_eq_mul] using
      (Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1
        (integrable_softThreshold_add_sub_sq lam θ θ 0 1)
  have hp1 : Integrable p := integrable_gaussianPDFReal 0 1
  calc softThresholdRisk lam θ - θ ^ 2
      = ∫ z, p z * ((softThreshold lam (θ + z) - θ) ^ 2 - θ ^ 2) := by
        simp_rw [mul_sub]
        rw [integral_sub hrisk (hp1.mul_const _), integral_mul_const,
          integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul, softThresholdRisk_def,
          integral_gaussianReal_eq_integral_smul one_ne_zero]
        simp only [smul_eq_mul, p]
    _ = ∫ z, (Ioi (lam - θ)).indicator g z + (Ioi (lam + θ)).indicator g (-z) :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = _ := by
        rw [integral_add (hg.indicator measurableSet_Ioi)
          ((hg.indicator measurableSet_Ioi).comp_neg),
          integral_neg_eq_self (fun z ↦ (Ioi (lam + θ)).indicator g z),
          integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi]

/-- **The derivative of the risk** (Johnstone, (8.5)): for `λ ≥ 0`,
`∂/∂θ (r(λ, θ) - θ²) = -2θ P(|θ + Z| > λ)`, where
`P(|θ + Z| > λ) = P(Z > λ - θ) + P(Z > λ + θ)`. -/
theorem hasDerivAt_softThresholdRisk_sub_sq {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    HasDerivAt (fun t ↦ softThresholdRisk lam t - t ^ 2)
      (-(2 * θ * ((gaussianReal 0 1).real (Ioi (lam - θ)) +
        (gaussianReal 0 1).real (Ioi (lam + θ))))) θ := by
  set p := gaussianPDFReal 0 1
  set A : ℝ → ℝ := fun a ↦ ∫ z in Ioi a, p z * (z - lam) ^ 2
  set B : ℝ → ℝ := fun a ↦ ∫ z in Ioi a, p z
  have hq : Integrable (fun z ↦ p z * (z - lam) ^ 2) := by
    simpa [smul_eq_mul] using
      (Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1
        ((memLp_id_gaussianReal 2).sub (memLp_const lam)).integrable_sq
  have hp1 : Integrable p := integrable_gaussianPDFReal 0 1
  have hA (a : ℝ) : HasDerivAt A (-(p a * (a - lam) ^ 2)) a :=
    hq.integrableOn.hasDerivAt_integral_Ioi
      ((Probability.hasDerivAt_gaussianPDFReal 0 1 a).continuousAt.mul (by fun_prop))
      (sub_one_lt a)
  have hB (a : ℝ) : HasDerivAt B (-p a) a :=
    hp1.integrableOn.hasDerivAt_integral_Ioi
      (Probability.hasDerivAt_gaussianPDFReal 0 1 a).continuousAt (sub_one_lt a)
  have hsplit (a t : ℝ) : ∫ z in Ioi a, p z * ((z - lam) ^ 2 - t ^ 2) = A a - B a * t ^ 2 := by
    simp_rw [mul_sub]
    rw [integral_sub hq.integrableOn (hp1.integrableOn.mul_const _), integral_mul_const]
  have e : (fun t ↦ softThresholdRisk lam t - t ^ 2) =
      fun t ↦ (A (lam - t) - B (lam - t) * t ^ 2) + (A (lam + t) - B (lam + t) * t ^ 2) := by
    funext t
    rw [softThresholdRisk_sub_sq_eq hlam t, hsplit, hsplit]
  have hl : HasDerivAt (fun t : ℝ ↦ lam - t) (-1) θ := by
    simpa using (hasDerivAt_id θ).const_sub lam
  have hr : HasDerivAt (fun t : ℝ ↦ lam + t) 1 θ := by
    simpa using (hasDerivAt_id θ).const_add lam
  have h2 := hasDerivAt_pow 2 θ
  have total := (((hA _).comp θ hl).sub (((hB _).comp θ hl).mul h2)).add
    (((hA _).comp θ hr).sub (((hB _).comp θ hr).mul h2))
  rw [e]
  convert total using 1
  · ext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  rw [Probability.measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero,
    Probability.measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero]
  simp only [Function.comp_def, B, p]
  ring

/-- At a level `λ ≤ 0` the risk is largest at `θ = 0`: `r(λ, θ) ≤ r(λ, 0)`, since the error
`Z - λ sign (θ + Z)` is at most `|Z| + |λ|` in absolute value, with equality at `θ = 0`. -/
theorem softThresholdRisk_le_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (θ : ℝ) :
    softThresholdRisk lam θ ≤ softThresholdRisk lam 0 := by
  have hpt (z : ℝ) : (softThreshold lam (θ + z) - θ) ^ 2 ≤ (|z| - lam) ^ 2 := by
    rw [softThreshold_of_nonpos hlam, ← sq_abs (|z| - lam)]
    refine sq_le_sq' ?_ ?_ <;> rw [abs_of_nonneg (by linarith [abs_nonneg z])]
    · nlinarith [abs_le.1 (Real.abs_sign_le_one (θ + z)), neg_abs_le z]
    · nlinarith [abs_le.1 (Real.abs_sign_le_one (θ + z)), le_abs_self z]
  have hq : Integrable (fun z : ℝ ↦ (|z| - lam) ^ 2) (gaussianReal 0 1) := by
    refine (((TauCeti.integrable_pow_gaussianReal 0 1 2).sub
      ((Probability.integrable_abs_gaussianReal 0 1).const_mul (2 * lam))).add
        (integrable_const (lam ^ 2))).congr (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← sq_abs z]
    ring
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  calc softThresholdRisk lam θ ≤ ∫ z, (|z| - lam) ^ 2 ∂gaussianReal 0 1 :=
        integral_mono (integrable_softThreshold_add_sub_sq lam θ θ 0 1) hq hpt
    _ = softThresholdRisk lam 0 := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne (gaussianReal 0 1) 0] with z hz
        rw [zero_add, sub_zero, softThreshold_of_nonpos hlam]
        rcases lt_or_gt_of_ne hz with h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]
          ring
        · rw [Real.sign_of_pos h, abs_of_pos h]
          ring

/-- **The risk bound `r(λ, 0) + θ²`** (Johnstone, Lemma 8.3): `r(λ, θ) ≤ r(λ, 0) + θ²` for every
level `λ`. For `λ ≥ 0`, `r(λ, θ) - θ²` decreases in `|θ|`. -/
theorem softThresholdRisk_le_add_sq (lam θ : ℝ) :
    softThresholdRisk lam θ ≤ softThresholdRisk lam 0 + θ ^ 2 := by
  rcases le_total lam 0 with hlam | hlam
  · linarith [softThresholdRisk_le_of_nonpos hlam θ, sq_nonneg θ]
  set G : ℝ → ℝ := fun t ↦ softThresholdRisk lam t - t ^ 2
  have hG := hasDerivAt_softThresholdRisk_sub_sq hlam
  have hcont : Continuous G := continuous_iff_continuousAt.2 fun t ↦ (hG t).continuousAt
  have hP (t : ℝ) : 0 ≤ (gaussianReal 0 1).real (Ioi (lam - t)) +
      (gaussianReal 0 1).real (Ioi (lam + t)) := by positivity
  suffices G θ ≤ G 0 by simp only [G] at this; linarith
  rcases le_total 0 θ with hθ | hθ
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont.continuousOn
      (fun t _ ↦ (hG t).hasDerivWithinAt) (fun t ht ↦ ?_) self_mem_Ici hθ hθ
    rw [interior_Ici, mem_Ioi] at ht
    have := hP t
    nlinarith
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0) hcont.continuousOn
      (fun t _ ↦ (hG t).hasDerivWithinAt) (fun t ht ↦ ?_) hθ self_mem_Iic hθ
    rw [interior_Iic, mem_Iio] at ht
    have := hP t
    nlinarith

/-- **The risk bound** (Johnstone, Lemma 8.3 and (8.12)): for `λ ≥ 0` and every `θ`,
`r(λ, θ) ≤ min (r(λ, 0) + θ²) (1 + λ²)` and `r(λ, θ) ≤ r(λ, 0) + min θ² (1 + λ²)`. -/
theorem softThresholdRisk_le {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    softThresholdRisk lam θ ≤ min (softThresholdRisk lam 0 + θ ^ 2) (1 + lam ^ 2) ∧
      softThresholdRisk lam θ ≤ softThresholdRisk lam 0 + min (θ ^ 2) (1 + lam ^ 2) := by
  have h1 := softThresholdRisk_le_add_sq lam θ
  have h2 := softThresholdRisk_le_one_add_sq hlam θ
  have h0 := softThresholdRisk_nonneg lam 0
  refine ⟨le_min h1 h2, ?_⟩
  rcases le_total (θ ^ 2) (1 + lam ^ 2) with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    linarith

/-! ### The oracle inequality -/

/-- **Scaling of the risk**: for `σ ≥ 0`, soft thresholding at level `σ λ` of an observation
`Y ~ N(m, σ²)` has mean squared error `σ² r(λ, m / σ)`. -/
theorem integral_softThreshold_sub_sq_gaussianReal {σ : ℝ} (hσ : 0 ≤ σ) (lam m : ℝ) :
    ∫ y, (softThreshold (σ * lam) y - m) ^ 2 ∂gaussianReal m (σ ^ 2).toNNReal =
      σ ^ 2 * softThresholdRisk lam (m / σ) := by
  rcases hσ.eq_or_lt with rfl | hσ
  · simp
  have hmap : gaussianReal m (σ ^ 2).toNNReal = (gaussianReal 0 1).map (fun z ↦ m + σ * z) := by
    rw [Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [hmap, integral_map (by fun_prop) (by fun_prop), softThresholdRisk_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have e : m + σ * z = σ * (m / σ + z) := by field_simp
  simp only [e, softThreshold_mul hσ.le]
  field_simp

/-- The one-coordinate oracle bound: for `σ ≥ 0`, soft thresholding at level `σ λ` of
`Y ~ N(m, σ²)` has mean squared error at most `σ² r(λ, 0) + (1 + λ²) min (m², σ²)`. -/
theorem integral_softThreshold_sub_sq_gaussianReal_le {σ : ℝ} (hσ : 0 ≤ σ) (lam m : ℝ) :
    ∫ y, (softThreshold (σ * lam) y - m) ^ 2 ∂gaussianReal m (σ ^ 2).toNNReal ≤
      σ ^ 2 * softThresholdRisk lam 0 + (1 + lam ^ 2) * min (m ^ 2) (σ ^ 2) := by
  rcases hσ.eq_or_lt with rfl | hσ'
  · simp [min_eq_right (sq_nonneg m)]
  rw [integral_softThreshold_sub_sq_gaussianReal hσ]
  rcases le_total lam 0 with hlam | hlam
  · have : 0 ≤ (1 + lam ^ 2) * min (m ^ 2) (σ ^ 2) :=
      mul_nonneg (by positivity) (le_min (sq_nonneg _) (sq_nonneg _))
    nlinarith [softThresholdRisk_le_of_nonpos hlam (m / σ), sq_nonneg σ]
  have h := (softThresholdRisk_le hlam (m / σ)).2
  have hmin : σ ^ 2 * min ((m / σ) ^ 2) (1 + lam ^ 2) ≤ (1 + lam ^ 2) * min (m ^ 2) (σ ^ 2) := by
    have e : σ ^ 2 * (m / σ) ^ 2 = m ^ 2 := by field_simp
    rcases le_total (m ^ 2) (σ ^ 2) with hm | hm
    · rw [min_eq_left hm]
      nlinarith [min_le_left ((m / σ) ^ 2) (1 + lam ^ 2), sq_nonneg lam, sq_nonneg m]
    · rw [min_eq_right hm]
      nlinarith [min_le_right ((m / σ) ^ 2) (1 + lam ^ 2), sq_nonneg σ]
  nlinarith [sq_nonneg σ]

/-- **The soft-threshold oracle inequality** (Johnstone, Proposition 8.8): in the finite Gaussian
sequence model `Y = θ + σ ξ` on `ι → ℝ` with `n = |ι|` coordinates and `σ ≥ 0`, soft thresholding
at `λ = σ √(2 log n)` satisfies `E ‖η_λ(Y) - θ‖² ≤ (2 log n + 1) (σ² + ∑ min (θ i²) σ²)`. -/
theorem soft_threshold_oracle {ι : Type*} [Fintype ι] {σ : ℝ} (hσ : 0 ≤ σ) (θ : ι → ℝ) :
    ∫ y, ∑ i, (softThreshold (σ * √(2 * Real.log (Fintype.card ι))) (y i) - θ i) ^ 2
        ∂(Measure.pi fun i ↦ gaussianReal (θ i) (σ ^ 2).toNNReal) ≤
      (2 * Real.log (Fintype.card ι) + 1) * (σ ^ 2 + ∑ i, min (θ i ^ 2) (σ ^ 2)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set lam := √(2 * Real.log n)
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hlam2 : lam ^ 2 = 2 * Real.log n := Real.sq_sqrt (by positivity)
  have hlam : 0 ≤ lam := Real.sqrt_nonneg _
  have hn : n * softThresholdRisk lam 0 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (softThresholdRisk_zero_le hlam) (by positivity)).trans ?_
    rw [hlam2, show -(2 * Real.log n) / 2 = -Real.log n by ring, Real.exp_neg]
    rcases (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ n).eq_or_lt with h | h
    · rw [show n = 0 from h.symm]
      simp
    · rw [Real.exp_log h, mul_inv_cancel₀ h.ne']
  have hcoord (i : ι) := integral_softThreshold_sub_sq_gaussianReal_le hσ lam (θ i)
  have hint (i : ι) : Integrable (fun y : ι → ℝ ↦ (softThreshold (σ * lam) (y i) - θ i) ^ 2)
      (Measure.pi fun i ↦ gaussianReal (θ i) (σ ^ 2).toNNReal) := by
    refine integrable_comp_eval (μ := fun i ↦ gaussianReal (θ i) (σ ^ 2).toNNReal)
      (f := fun y ↦ (softThreshold (σ * lam) y - θ i) ^ 2) ?_
    simpa using integrable_softThreshold_add_sub_sq (σ * lam) 0 (θ i) (θ i) _
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  calc ∑ i, ∫ y, (softThreshold (σ * lam) (y i) - θ i) ^ 2
        ∂(Measure.pi fun i ↦ gaussianReal (θ i) (σ ^ 2).toNNReal)
      = ∑ i, ∫ y, (softThreshold (σ * lam) y - θ i) ^ 2 ∂gaussianReal (θ i) (σ ^ 2).toNNReal :=
        Finset.sum_congr rfl fun i _ ↦ integral_comp_eval
          (μ := fun i ↦ gaussianReal (θ i) (σ ^ 2).toNNReal)
          (f := fun y ↦ (softThreshold (σ * lam) y - θ i) ^ 2) (by fun_prop)
    _ ≤ ∑ i, (σ ^ 2 * softThresholdRisk lam 0 + (1 + lam ^ 2) * min (θ i ^ 2) (σ ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = σ ^ 2 * (n * softThresholdRisk lam 0) + (1 + lam ^ 2) * ∑ i, min (θ i ^ 2) (σ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ ≤ σ ^ 2 * 1 + (1 + lam ^ 2) * ∑ i, min (θ i ^ 2) (σ ^ 2) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ ∑ i, min (θ i ^ 2) (σ ^ 2) :=
          Finset.sum_nonneg fun i _ ↦ le_min (sq_nonneg _) (sq_nonneg _)
        rw [hlam2]
        nlinarith [sq_nonneg σ]

end TauCeti
