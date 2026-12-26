/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Statistics.Learning.Privacy.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Statistics.Learning.Privacy.Mechanisms
import TauCeti.Statistics.Minimax.LeCam
import TauCeti.Statistics.Minimax.Risk

/-!
# The local minimax rate of a private mean

`TauCeti.localMinimaxMeanRisk n ε` is the minimax mean squared error for the mean of a law on
`[-1, 1]` over noninteractive protocols: each of `n` individuals releases its observation through
its own Markov kernel `ℝ → ℝ`, which is `ε`-locally private on inputs in `[-1, 1]`, and a
measurable estimator is applied to the `n` releases. For `0 < ε ≤ 1` and `n ≥ 1` it is of order
`min (1, 1 / (n ε²))`.

## Main results

* `TauCeti.ofReal_min_div_le_localMinimaxMeanRisk`: for all `n` and `ε` the risk is at least
  `min (1, 1 / (n ε²)) / 192` (with `1 / 0 = 0`).
* `TauCeti.localMinimaxMeanRisk_le_one`: for `ε ≥ 0` the risk is at most `1`.
* `TauCeti.localMinimaxMeanRisk_le_ofReal_div`: for `n ≥ 1` and `ε > 0` the risk is at most
  `(2 + 16 / ε²) / n`, attained by Laplace releases of scale `2 / ε` and their sample mean.
* `TauCeti.privateMean_minimax_local`: for `0 < ε ≤ 1` and `n ≥ 1` the risk lies between
  `min (1, 1 / (n ε²)) / 192` and `18 min (1, 1 / (n ε²))`.
* `TauCeti.localMinimaxMeanRisk_le_iSup`: the largest risk of one protocol and one estimator
  bounds the minimax risk.
* `TauCeti.isLocallyPrivate_laplaceMeasure`: Laplace noise of scale `b` added to a real query `f`
  with `|f x - f x'| / b ≤ ε` is `ε`-locally private.

The lower bound is Le Cam's two-point method for the laws on `{-1, 1}` with means `±δ`: a release
kernel changes the probability of each event by a factor within `4 ε δ` of `1` between the two
input laws, from local privacy when `ε ≤ 1` and from `δ ≤ 1 / 2` when `ε > 1`, so the relative
entropy of the two laws of the `n` releases is at most `16 n ε² δ²`.

## References

* J. C. Duchi, M. I. Jordan and M. J. Wainwright, *Local privacy and statistical minimax rates*,
  FOCS 2013, Proposition 1.

The statements and the Laplace protocol are adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/Privacy/LocalEstimation.lean`
(`localMeanRisk_minimax_order`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set

open scoped ENNReal unitInterval

namespace TauCeti

/-- The minimax mean squared error for the mean of a law on `[-1, 1]` over estimators computed
from `n` noninteractive `ε`-locally private releases with values in `ℝ`. -/
def localMinimaxMeanRisk (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Fin n → Kernel ℝ ℝ)
    (_ : ∀ i, IsMarkovKernel (Q i) ∧ IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ Q i x) ε)
    (est : (Fin n → ℝ) → ℝ) (_ : Measurable est),
    ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
      ∫⁻ z, ENNReal.ofReal ((est z - ∫ x, x ∂P) ^ 2) ∂(Measure.pi fun i ↦ Q i ∘ₘ P)

/-- The defining formula of `localMinimaxMeanRisk`. -/
theorem localMinimaxMeanRisk_def (n : ℕ) (ε : ℝ) :
    localMinimaxMeanRisk n ε =
      ⨅ (Q : Fin n → Kernel ℝ ℝ)
        (_ : ∀ i, IsMarkovKernel (Q i) ∧ IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ Q i x) ε)
        (est : (Fin n → ℝ) → ℝ) (_ : Measurable est),
        ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
          ∫⁻ z, ENNReal.ofReal ((est z - ∫ x, x ∂P) ^ 2) ∂(Measure.pi fun i ↦ Q i ∘ₘ P) :=
  (rfl)

/-- The risk of one protocol and one estimator at one law on `[-1, 1]` bounds
`localMinimaxMeanRisk` from above. -/
theorem localMinimaxMeanRisk_le_iSup {n : ℕ} {ε : ℝ} (Q : Fin n → Kernel ℝ ℝ)
    (hQ : ∀ i, IsMarkovKernel (Q i) ∧ IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ Q i x) ε)
    {est : (Fin n → ℝ) → ℝ} (hest : Measurable est) :
    localMinimaxMeanRisk n ε ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ z, ENNReal.ofReal ((est z - ∫ x, x ∂P) ^ 2) ∂(Measure.pi fun i ↦ Q i ∘ₘ P) :=
  iInf₂_le_of_le Q hQ (iInf₂_le est hest)

/-! ### The lower bound -/

/-- A release kernel that is `ε`-locally private on `[-1, 1]` changes the probability of each event
by a factor within `4 ε δ` of `1` between the laws on `{-1, 1}` with means `δ` and `-δ`, for
`0 ≤ δ ≤ 1 / 2`. -/
private theorem abs_measureReal_comp_bernoulliMeasure_sub_le {Y : Type*} [MeasurableSpace Y]
    (Q : Kernel ℝ Y) [IsMarkovKernel Q] {ε δ : ℝ}
    (hQ : IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ Q x) ε) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    {p q : I} (hp : (p : ℝ) = (1 + δ) / 2) (hq : (q : ℝ) = (1 - δ) / 2) {A : Set Y}
    (hA : MeasurableSet A) :
    |(Q ∘ₘ Ber((1 : ℝ), -1, p)).real A - (Q ∘ₘ Ber((1 : ℝ), -1, q)).real A| ≤
      4 * ε * δ * (Q ∘ₘ Ber((1 : ℝ), -1, q)).real A := by
  have hreal (r : I) : (Q ∘ₘ Ber((1 : ℝ), -1, r)).real A =
      r * (Q 1).real A + (1 - r) * (Q (-1)).real A := by
    rw [Measure.bind_apply_real Q.aemeasurable hA (ae_of_all _ fun x ↦ by finiteness),
      integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
  set u := (Q 1).real A
  set v := (Q (-1)).real A
  have hu : u ≤ Real.exp ε * v :=
    hQ.measureReal_le ⟨1, by norm_num, le_rfl⟩ ⟨-1, le_rfl, by norm_num⟩ hA
  have hv : v ≤ Real.exp ε * u :=
    hQ.measureReal_le ⟨-1, le_rfl, by norm_num⟩ ⟨1, by norm_num, le_rfl⟩ hA
  have hu0 : 0 ≤ u := measureReal_nonneg
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hε : 0 ≤ ε := hQ.nonneg (x := ⟨1, by norm_num, le_rfl⟩) (B := univ) (by simp)
  set w := (1 - δ) / 2 * u + (1 - (1 - δ) / 2) * v
  have hdiff : (1 + δ) / 2 * u + (1 - (1 + δ) / 2) * v - w = δ * (u - v) := by ring
  rw [hreal, hreal, hp, hq, hdiff, abs_mul, abs_of_nonneg hδ0, mul_comm (4 * ε) δ, mul_assoc δ]
  refine mul_le_mul_of_nonneg_left ?_ hδ0
  -- `w` is a mixture of `u` and `v` with both weights at least `1 / 4`
  have hwu : u ≤ 4 * w := by nlinarith
  have hwv : v ≤ 4 * w := by nlinarith
  rw [abs_le]
  rcases le_or_gt ε 1 with hε1 | hε1
  · -- for `ε ≤ 1`, `e^ε ≤ 1 + 2 ε`
    have he : Real.exp ε ≤ 1 + 2 * ε := by
      have := Real.abs_exp_sub_one_le (x := ε) (by rwa [abs_of_nonneg hε])
      rw [abs_of_nonneg hε] at this
      linarith [le_abs_self (Real.exp ε - 1)]
    have hu' : u - v ≤ 2 * ε * v := by nlinarith
    have hv' : v - u ≤ 2 * ε * u := by nlinarith
    have hw0 : 0 ≤ ε * w := by nlinarith
    rcases le_total u v with h | h
    · have huw : u ≤ w := by nlinarith
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left huw hε]
    · have hvw : v ≤ w := by nlinarith
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hvw hε]
  · constructor <;> nlinarith

/-- For release kernels that are `ε`-locally private on `[-1, 1]`, the relative entropy between the
laws of the `n` releases under the laws on `{-1, 1}` with means `δ` and `-δ` is at most
`n (4 ε δ)²`, for `0 ≤ δ ≤ 1 / 2`. -/
private theorem klDiv_pi_comp_bernoulliMeasure_le {n : ℕ} {ε δ : ℝ} (Q : Fin n → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (Q i)] (hQ : ∀ i, IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ Q i x) ε)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {p q : I} (hp : (p : ℝ) = (1 + δ) / 2)
    (hq : (q : ℝ) = (1 - δ) / 2) :
    klDiv (Measure.pi fun i ↦ Q i ∘ₘ Ber((1 : ℝ), -1, p))
        (Measure.pi fun i ↦ Q i ∘ₘ Ber((1 : ℝ), -1, q)) ≤
      ENNReal.ofReal (n * (4 * ε * δ) ^ 2) := by
  rw [klDiv_pi]
  calc ∑ i, klDiv (Q i ∘ₘ Ber((1 : ℝ), -1, p)) (Q i ∘ₘ Ber((1 : ℝ), -1, q))
      ≤ ∑ _i : Fin n, ENNReal.ofReal ((4 * ε * δ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa using Measure.klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le _ _
          fun A hA ↦ abs_measureReal_comp_bernoulliMeasure_sub_le (Q i) (hQ i) hδ0 hδ hp hq hA
    _ = ENNReal.ofReal (n * (4 * ε * δ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]

/-- Le Cam's two-point bound for a protocol and an estimator: if the laws of the `n` releases under
the laws on `{-1, 1}` with means `δ` and `-δ` have relative entropy at most `1`, the largest risk
over the laws on `[-1, 1]` is at least `δ² / 12`. -/
private theorem ofReal_div_le_iSup_of_klDiv_le_one {n : ℕ} (Q : Fin n → Kernel ℝ ℝ)
    [∀ i, IsMarkovKernel (Q i)] {est : (Fin n → ℝ) → ℝ} (hest : Measurable est) {δ : ℝ}
    (hδ0 : 0 ≤ δ) {p q : I} (hp : (p : ℝ) = (1 + δ) / 2) (hq : (q : ℝ) = (1 - δ) / 2)
    (hKL : klDiv (Measure.pi fun i ↦ Q i ∘ₘ Ber((1 : ℝ), -1, p))
      (Measure.pi fun i ↦ Q i ∘ₘ Ber((1 : ℝ), -1, q)) ≤ ENNReal.ofReal 1) :
    ENNReal.ofReal (δ ^ 2 / 12) ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ z, ENNReal.ofReal ((est z - ∫ x, x ∂P) ^ 2) ∂(Measure.pi fun i ↦ Q i ∘ₘ P) := by
  let r : Bool → I := fun b ↦ if b then p else q
  let K : Kernel Bool (Fin n → ℝ) :=
    ⟨fun b ↦ Measure.pi fun i ↦ Q i ∘ₘ Ber((1 : ℝ), -1, r b), measurable_of_countable _⟩
  have : IsMarkovKernel K := ⟨fun b ↦ by
    simp only [K, Kernel.coe_mk]
    infer_instance⟩
  -- the parameter is the mean, `2 r - 1`
  let g : Bool → ℝ := fun b ↦ ∫ x, x ∂Ber((1 : ℝ), -1, r b)
  have hs : 2 * δ ≤ dist (g true) (g false) := by
    simp only [g, r, integral_bernoulliMeasure, smul_eq_mul, ite_true, Bool.false_eq_true,
      ite_false, hp, hq, Real.dist_eq]
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine le_trans ?_ ((minimaxRisk_ge_of_klDiv K g true false hδ0 hs zero_le_one hKL).trans
    ((minimaxRisk_le_iSup_lintegral _ K hest).trans (iSup_le fun b ↦ ?_)))
  · -- `exp (-1) ≥ 1 / 3`
    have he : 1 / 3 ≤ Real.exp (-1) := le_trans (by norm_num) Real.exp_neg_one_gt_d9.le
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [le_max_left (Real.exp (-1) / 4) ((1 - √(1 / 2)) / 2), sq_nonneg δ]
  · refine le_iSup₂_of_le (Ber((1 : ℝ), -1, r b))
      ⟨inferInstance, bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl
        (by norm_num) (by norm_num)⟩ (le_of_eq ?_)
    simp only [K, Kernel.coe_mk, g, Real.dist_eq, sq_abs]

/-- **The lower bound for the local minimax risk of a private mean.** For every number `n` of
individuals and every `ε`, the minimax mean squared error is at least
`min (1, 1 / (n ε²)) / 192`; for `n = 0` or `ε = 0` the bound is `0`, since `1 / 0 = 0`. -/
theorem ofReal_min_div_le_localMinimaxMeanRisk (n : ℕ) (ε : ℝ) :
    ENNReal.ofReal (min 1 (1 / (n * ε ^ 2)) / 192) ≤ localMinimaxMeanRisk n ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases eq_or_ne ε 0 with rfl | hε0
  · simp
  rw [localMinimaxMeanRisk_def]
  refine le_iInf₂ fun Q hQ ↦ le_iInf₂ fun est hest ↦ ?_
  have := fun i ↦ (hQ i).1
  have hε : 0 < ε := hε0.symm.lt_of_le <|
    (hQ ⟨0, hn⟩).2.nonneg (x := ⟨1, by norm_num, le_rfl⟩) (B := univ) (by simp)
  -- the two input laws on `{-1, 1}` have means `δ` and `-δ`, with `δ² = m / 16`
  set m := min 1 (1 / (n * ε ^ 2))
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm : m * (n * ε ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set δ := √m / 4
  have hδ0 : 0 ≤ δ := by positivity
  have hδsq : δ ^ 2 = m / 16 := by rw [div_pow, Real.sq_sqrt hm0]; norm_num
  have hδ : δ ≤ 1 / 2 := by nlinarith
  -- the relative entropy of the two laws of the releases is at most `n (4 ε δ)² ≤ 1`
  have hKL := klDiv_pi_comp_bernoulliMeasure_le Q (fun i ↦ (hQ i).2) hδ0 hδ
    (p := ⟨(1 + δ) / 2, by constructor <;> linarith⟩)
    (q := ⟨(1 - δ) / 2, by constructor <;> linarith⟩) rfl rfl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_div_le_iSup_of_klDiv_le_one Q hest hδ0
    rfl rfl (hKL.trans (ENNReal.ofReal_le_ofReal ?_)))
  · rw [hδsq]
    linarith
  · rw [mul_pow, mul_pow, hδsq]
    linarith

/-! ### The upper bounds -/

/-- For `ε ≥ 0` the local minimax risk of a private mean is at most `1`: a release that carries
no information and the estimate `0` have mean squared error `(∫ x dP)² ≤ 1`. -/
theorem localMinimaxMeanRisk_le_one {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    localMinimaxMeanRisk n ε ≤ 1 := by
  refine (localMinimaxMeanRisk_le_iSup (fun _ ↦ Kernel.const ℝ (Measure.dirac 0))
    (fun _ ↦ ⟨inferInstance, isLocallyPrivate_iff.2 fun x x' B _ ↦ ?_⟩)
    (measurable_const (a := (0 : ℝ)))).trans (iSup₂_le fun P hP ↦ ?_)
  · simp only [Kernel.const_apply]
    exact le_mul_of_one_le_left measureReal_nonneg (Real.one_le_exp_iff.2 hε)
  · have := hP.1
    have hae : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.2 hP.2
    have hθ : |∫ x, x ∂P| ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (f := fun x : ℝ ↦ x) (C := 1)
        (hae.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact abs_le.2 hx)
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rwa [zero_sub, neg_sq, sq_le_one_iff_abs_le_one]

/-- Laplace noise of scale `b` added to a query `f` is `ε`-locally private as soon as
`|f x - f x'| / b ≤ ε` for all inputs `x` and `x'`. -/
theorem isLocallyPrivate_laplaceMeasure {X : Type*} (f : X → ℝ) {b ε : ℝ}
    (hsens : ∀ x x', |f x - f x'| / b ≤ ε) :
    IsLocallyPrivate (fun x ↦ Probability.laplaceMeasure (f x) b) ε := by
  rcases le_or_gt b 0 with hb | hb
  · simp [Probability.laplaceMeasure_of_nonpos hb]
  classical
  have := Probability.isProbabilityMeasure_laplaceMeasure hb
  -- one record, one coordinate: the Laplace mechanism, read off at its only coordinate
  let g : (Fin 1 → X) → Fin 1 → ℝ := fun D _ ↦ f (D 0)
  have hDP : IsDifferentiallyPrivate (laplaceMechanism g b) ε 0 :=
    isDifferentiallyPrivate_laplaceMechanism_of_le g fun D D' _ ↦ by
      simpa [g] using hsens (D 0) (D' 0)
  have hLP : IsLocallyPrivate (fun x ↦ laplaceMechanism g b fun _ ↦ x) ε :=
    isLocallyPrivate_iff_isDifferentiallyPrivate.2 <| by
      convert hDP using 2 with D
      simp only [laplaceMechanism_def, g]
  convert hLP.postProcess (fun _ ↦ inferInstance)
    (Kernel.deterministic (fun y : Fin 1 → ℝ ↦ y 0) (measurable_pi_apply 0)) using 2 with x
  rw [Measure.deterministic_comp_eq_map, laplaceMechanism_def]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ Probability.laplaceMeasure (f x) b) 0).map_eq.symm

/-- Under a law with no mass outside `[-1, 1]`, the release through a kernel `L` that adds Laplace
noise of scale `b > 0` has second moment at most `2 + 4 b²`. -/
private theorem lintegral_sq_comp_laplace_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (-1 : ℝ) 1)ᶜ = 0) {b : ℝ} (hb : 0 < b) (L : Kernel ℝ ℝ)
    (hL : ∀ x, L x = Probability.laplaceMeasure x b) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(L ∘ₘ P) ≤ ENNReal.ofReal (2 + 4 * b ^ 2) := by
  have hae : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.2 hP
  rw [Measure.lintegral_bind L.aemeasurable (by fun_prop)]
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (2 + 4 * b ^ 2))
    (hae.mono fun x hx ↦ ?_)).trans_eq (by simp)
  rw [hL x]
  have := Probability.isProbabilityMeasure_laplaceMeasure hb x
  have hI : Integrable (fun y ↦ 2 * |y - x| ^ 2 + 2) (Probability.laplaceMeasure x b) :=
    ((Probability.integrable_pow_abs_sub_laplaceMeasure x 2).const_mul 2).add (integrable_const 2)
  -- `y² ≤ 2 (y - x)² + 2 x²` and `x² ≤ 1`
  calc ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Probability.laplaceMeasure x b
      ≤ ∫⁻ y, ENNReal.ofReal (2 * |y - x| ^ 2 + 2) ∂Probability.laplaceMeasure x b :=
        lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal <| by
          rw [sq_abs]
          nlinarith [sq_nonneg (y - 2 * x), hx.1, hx.2]
    _ = ENNReal.ofReal (∫ y, 2 * |y - x| ^ 2 + 2 ∂Probability.laplaceMeasure x b) :=
        (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ by positivity)).symm
    _ = ENNReal.ofReal (2 + 4 * b ^ 2) := by
        rw [integral_add ((Probability.integrable_pow_abs_sub_laplaceMeasure x 2).const_mul 2)
          (integrable_const 2), integral_const_mul,
          Probability.integral_pow_abs_sub_laplaceMeasure hb]
        simp only [Nat.factorial_two, Nat.cast_ofNat, integral_const, probReal_univ, one_smul]
        ring_nf

/-- Under a law `P` with no mass outside `[-1, 1]`, the release through a Markov kernel `L` that
adds Laplace noise of scale `b > 0` is square integrable, has the mean of `P` as its mean, and has
variance at most `2 + 4 b²`. -/
private theorem comp_laplace_moments {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (-1 : ℝ) 1)ᶜ = 0) {b : ℝ} (hb : 0 < b) (L : Kernel ℝ ℝ) [IsMarkovKernel L]
    (hL : ∀ x, L x = Probability.laplaceMeasure x b) :
    MemLp (fun y : ℝ ↦ y) 2 (L ∘ₘ P) ∧ ∫ y, y ∂(L ∘ₘ P) = ∫ x, x ∂P ∧
      ∫ y, (y - ∫ x, x ∂P) ^ 2 ∂(L ∘ₘ P) ≤ 2 + 4 * b ^ 2 := by
  have hlin := lintegral_sq_comp_laplace_le hP hb L hL
  have hid : MemLp (fun y : ℝ ↦ y) 2 (L ∘ₘ P) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 ⟨by fun_prop,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2
        (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hmean : ∫ y, y ∂(L ∘ₘ P) = ∫ x, x ∂P := by
    rw [Measure.integral_bind L.aemeasurable (hid.integrable one_le_two)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hL x, Probability.integral_id_laplaceMeasure hb x]
  refine ⟨hid, hmean, ?_⟩
  -- the variance is at most the second moment
  rw [← hmean, ← variance_eq_integral aemeasurable_id']
  refine (variance_le_expectation_sq (X := fun y : ℝ ↦ y) (by fun_prop)).trans ?_
  simp only [Pi.pow_apply]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (by fun_prop)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

/-- **The upper bound for the local minimax risk of a private mean.** For `n ≥ 1` and `ε > 0`, the
minimax mean squared error is at most `(2 + 16 / ε²) / n`: this is attained by releasing each
observation with Laplace noise of scale `2 / ε` and estimating by the sample mean. -/
theorem localMinimaxMeanRisk_le_ofReal_div {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    localMinimaxMeanRisk n ε ≤ ENNReal.ofReal ((2 + 16 / ε ^ 2) / n) := by
  have hb : 0 < 2 / ε := by positivity
  let L : Kernel ℝ ℝ := ⟨fun x ↦ Probability.laplaceMeasure x (2 / ε),
    Probability.measurable_laplaceMeasure.comp (measurable_id.prodMk measurable_const)⟩
  have : IsMarkovKernel L := ⟨fun x ↦ Probability.isProbabilityMeasure_laplaceMeasure hb x⟩
  have hpriv : IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ L x) ε :=
    isLocallyPrivate_laplaceMeasure (fun x : Icc (-1 : ℝ) 1 ↦ (x : ℝ)) fun x x' ↦ by
      rw [div_le_iff₀ hb, mul_div_cancel₀ _ hε.ne', abs_le]
      constructor <;> linarith [x.property.1, x.property.2, x'.property.1, x'.property.2]
  have hmeas : Measurable fun z : Fin n → ℝ ↦ finiteMean ℝ z := by
    simp_rw [finiteMean_eq_inv_smul_sum]
    fun_prop
  refine (localMinimaxMeanRisk_le_iSup (fun _ ↦ L) (fun _ ↦ ⟨inferInstance, hpriv⟩) hmeas).trans
    (iSup₂_le fun P hP ↦ ?_)
  have := hP.1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- the law `ν` of one release has mean `θ` and variance at most `2 + 16 / ε²`
  set θ := ∫ x, x ∂P
  set ν := L ∘ₘ P
  obtain ⟨hid, hmean, hsq⟩ := comp_laplace_moments hP.2 hb L fun _ ↦ rfl
  have hsq' : ∫ y, (y - θ) ^ 2 ∂ν ≤ 2 + 16 / ε ^ 2 := hsq.trans_eq (by ring)
  -- the sample mean of `n` independent releases has mean squared error at most `1 / n` of that
  have h := integral_norm_finiteMean_sub_sq_le_of_forall_le
    (μ := Measure.pi fun _ : Fin n ↦ ν) (X := fun i z ↦ z i) (m := θ)
    (fun i ↦ hid.comp_measurePreserving (measurePreserving_eval _ i))
    (fun i ↦ (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i)
      (f := fun y : ℝ ↦ y) hid.aestronglyMeasurable).trans hmean)
    (fun i j hij ↦ (iIndepFun_pi (X := fun _ : Fin n ↦ fun y : ℝ ↦ y)
      fun _ ↦ aemeasurable_id).indepFun hij)
    (fun i ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i)
          (f := fun y : ℝ ↦ (y - θ) ^ 2) (by fun_prop)).trans_le hsq')
  simp only [Real.norm_eq_abs, sq_abs, Fintype.card_fin] at h
  have hint : Integrable (fun z : Fin n → ℝ ↦ (finiteMean ℝ z - θ) ^ 2)
      (Measure.pi fun _ ↦ ν) :=
    (hid.finiteMean_pi.sub (memLp_const θ)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The local minimax rate of a private mean.** For `0 < ε ≤ 1` and `n ≥ 1`, the minimax mean
squared error for the mean of a law on `[-1, 1]` from `n` noninteractive `ε`-locally private
releases is of order `min (1, 1 / (n ε²))`, with the constants `1 / 192` and `18`. -/
theorem privateMean_minimax_local : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ ε : ℝ,
    0 < ε → ε ≤ 1 →
    ENNReal.ofReal (c * min 1 (1 / (n * ε ^ 2))) ≤ localMinimaxMeanRisk n ε ∧
    localMinimaxMeanRisk n ε ≤ ENNReal.ofReal (C * min 1 (1 / (n * ε ^ 2))) := by
  refine ⟨1 / 192, 18, by norm_num, by norm_num, fun n hn ε hε hε1 ↦ ⟨?_, ?_⟩⟩
  · rw [one_div_mul_eq_div]
    exact ofReal_min_div_le_localMinimaxMeanRisk n ε
  rw [mul_min_of_nonneg _ _ (by norm_num), ENNReal.ofReal_min]
  refine le_min ((localMinimaxMeanRisk_le_one hε.le).trans ?_)
    ((localMinimaxMeanRisk_le_ofReal_div hn hε).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have h2 : 2 ≤ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (2 + 16 / ε ^ 2) / n ≤ (2 / ε ^ 2 + 16 / ε ^ 2) / n := by gcongr
      _ = 18 * (1 / (n * ε ^ 2)) := by field_simp; ring

end TauCeti
