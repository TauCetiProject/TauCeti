/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Statistics.Learning.Privacy.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Laplace.Mixture
import TauCeti.Probability.Kernel.OfFunOfCountable
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Statistics.Learning.Privacy.Local.Basic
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
  `(2 + 16 / ε²) / n`, using Laplace releases of scale `2 / ε` and their sample mean.
* `TauCeti.privateMean_minimax_local`: there are universal constants `0 < c ≤ C` such that for
  all `n ≥ 1` and `0 < ε ≤ 1` the risk lies between `c * min (1, 1 / (n ε²))` and
  `C * min (1, 1 / (n ε²))`.
* `TauCeti.localMinimaxMeanRisk_le_iSup`: the supremum of the risk over admissible laws
  for a fixed protocol and estimator bounds the minimax risk from above.
* `TauCeti.le_localMinimaxMeanRisk`: a common lower bound on these suprema bounds the
  minimax risk from below.

The lower bound is Le Cam's two-point method for the laws on `{-1, 1}` with means `±δ`.
Local privacy contraction for `ε ≤ 1` and data processing for `ε > 1` bound the relative entropy
of the two laws of the `n` releases by `16 n ε² δ²`.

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

/-- For a fixed admissible protocol and measurable estimator, the supremum of the risk
over all probability laws on `[-1, 1]` bounds `localMinimaxMeanRisk` from above. -/
theorem localMinimaxMeanRisk_le_iSup {n : ℕ} {ε : ℝ} (Q : Fin n → Kernel ℝ ℝ)
    (hQ : ∀ i, IsMarkovKernel (Q i) ∧ IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ Q i x) ε)
    {est : (Fin n → ℝ) → ℝ} (hest : Measurable est) :
    localMinimaxMeanRisk n ε ≤
      ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
        ∫⁻ z, ENNReal.ofReal ((est z - ∫ x, x ∂P) ^ 2) ∂(Measure.pi fun i ↦ Q i ∘ₘ P) :=
  iInf₂_le_of_le Q hQ (iInf₂_le est hest)

/-- A lower bound on the worst-case risk of every admissible protocol and measurable
estimator is a lower bound on the local minimax risk. -/
theorem le_localMinimaxMeanRisk {n : ℕ} {ε : ℝ} {b : ℝ≥0∞}
    (h : ∀ (Q : Fin n → Kernel ℝ ℝ),
      (∀ i, IsMarkovKernel (Q i) ∧ IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ Q i x) ε) →
      ∀ est : (Fin n → ℝ) → ℝ, Measurable est →
        b ≤ ⨆ (P : Measure ℝ) (_ : IsProbabilityMeasure P ∧ P (Icc (-1 : ℝ) 1)ᶜ = 0),
          ∫⁻ z, ENNReal.ofReal ((est z - ∫ x, x ∂P) ^ 2) ∂(Measure.pi fun i ↦ Q i ∘ₘ P)) :
    b ≤ localMinimaxMeanRisk n ε :=
  le_iInf₂ fun Q hQ ↦ le_iInf₂ (h Q hQ)

/-! ### The lower bound -/

/-- Bound the divergence of a single release by privacy contraction for small budgets
and by the divergence of the two input laws for large budgets. -/
private theorem klDiv_comp_bernoulliMeasure_le (Q : Kernel ℝ ℝ) [IsMarkovKernel Q] {ε δ : ℝ}
    (hQ : IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ Q x) ε) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    {p q : I} (hp : (p : ℝ) = (1 + δ) / 2) (hq : (q : ℝ) = (1 - δ) / 2) :
    klDiv (Q ∘ₘ Ber((1 : ℝ), -1, p)) (Q ∘ₘ Ber((1 : ℝ), -1, q)) ≤
      ENNReal.ofReal ((4 * ε * δ) ^ 2) := by
  rcases le_or_gt ε 1 with hε1 | hε1
  · let g : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hg : Measurable g := measurable_of_countable g
    let K := Q.comap g hg
    have hK : IsLocallyPrivate (fun b ↦ K b) ε := by
      have hm (b : Bool) : g b ∈ Icc (-1 : ℝ) 1 := by cases b <;> norm_num [g]
      exact isLocallyPrivate_iff.2 fun b c _ hA ↦
        hQ.measureReal_le ⟨g b, hm b⟩ ⟨g c, hm c⟩ hA
    have heq (r : I) : Q ∘ₘ Ber((1 : ℝ), -1, r) = K ∘ₘ Ber(true, false, r) := by
      rw [← show Ber(true, false, r).map g = Ber((1 : ℝ), -1, r) from
        map_bernoulliMeasure true false g r]
      exact Measure.bind_map hg.aemeasurable Q.aemeasurable
    rw [heq, heq]
    refine (K.klDiv_comp_le_of_isLocallyPrivate hK _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [tvDist_eq_two_mul_abs_measureReal_true (by simp),
      bernoulliMeasure_real_apply_singleton_left _ (by decide),
      bernoulliMeasure_real_apply_singleton_left _ (by decide), hp, hq,
      show (1 + δ) / 2 - (1 - δ) / 2 = δ by ring, abs_of_nonneg hδ0,
      mul_div_cancel_left₀ _ two_ne_zero,
      ← mul_pow]
    have hε := hQ.nonneg (x := ⟨1, by norm_num, le_rfl⟩) (B := univ) (by simp)
    have he := Real.abs_exp_sub_one_le (x := ε) (by rwa [abs_of_nonneg hε])
    rw [abs_of_nonneg hε] at he
    apply sq_le_sq.mpr
    rw [abs_mul, abs_of_nonneg hδ0, abs_of_nonneg (by positivity : 0 ≤ 4 * ε * δ)]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ0
  · refine (klDiv_comp_right_le _ _ Q).trans ?_
    suffices h : ∀ A, MeasurableSet A →
        |Ber((1 : ℝ), -1, p).real A - Ber((1 : ℝ), -1, q).real A| ≤
          4 * ε * δ * Ber((1 : ℝ), -1, q).real A by
      simpa using Measure.klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le _ _ h
    classical
    intro A hA
    have hε : 4 * δ ≤ 4 * ε * δ := by nlinarith
    simp only [bernoulliMeasure_real_apply _ hA, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, hp, hq]
    split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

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
        exact klDiv_comp_bernoulliMeasure_le (Q i) (hQ i) hδ0 hδ hp hq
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
    Kernel.ofFunOfCountable fun b ↦ Measure.pi fun i ↦ Q i ∘ₘ Ber((1 : ℝ), -1, r b)
  have : IsMarkovKernel K := Kernel.isMarkovKernel_ofFunOfCountable fun b ↦ by infer_instance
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
    simp only [K, Kernel.ofFunOfCountable_apply, g, Real.dist_eq, sq_abs]

/-- **The lower bound for the local minimax risk of a private mean.** For every number `n` of
individuals and every `ε`, the minimax mean squared error is at least
`min (1, 1 / (n ε²)) / 192`; for `n = 0` or `ε = 0` the bound is `0`, since `1 / 0 = 0`. -/
theorem ofReal_min_div_le_localMinimaxMeanRisk (n : ℕ) (ε : ℝ) :
    ENNReal.ofReal (min 1 (1 / (n * ε ^ 2)) / 192) ≤ localMinimaxMeanRisk n ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases eq_or_ne ε 0 with rfl | hε0
  · simp
  refine le_localMinimaxMeanRisk fun Q hQ est hest ↦ ?_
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

/-- **The upper bound for the local minimax risk of a private mean.** For `n ≥ 1` and `ε > 0`, the
minimax mean squared error is at most `(2 + 16 / ε²) / n`, by releasing each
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
  have hmeas : Measurable fun z : Fin n → ℝ ↦ finiteMean ℝ z :=
    continuous_finiteMean.measurable
  refine (localMinimaxMeanRisk_le_iSup (fun _ ↦ L) (fun _ ↦ ⟨inferInstance, hpriv⟩) hmeas).trans
    (iSup₂_le fun P hP ↦ ?_)
  have := hP.1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- the law `ν` of one release has the mean of `P` and variance at most `2 + 16 / ε²`
  set ν := L ∘ₘ P
  have hae : ∀ᵐ x ∂P, id x ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.2 hP.2
  have hmem := memLp_of_bounded hae measurable_id.aestronglyMeasurable 2
  have hL : ∀ x, L x = Probability.laplaceMeasure x (2 / ε) := fun _ ↦ rfl
  have hid : MemLp (fun y : ℝ ↦ y) 2 ν := Probability.memLp_two_id_comp_laplace hmem hL
  have hmean := Probability.integral_id_comp_laplace hb hL (hid.integrable one_le_two)
  have hsq' : variance id ν ≤ 2 + 16 / ε ^ 2 := by
    rw [Probability.variance_id_comp_laplace hmem hb hL]
    have hv := variance_le_sq_of_bounded hae measurable_id.aemeasurable
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
    linarith [show 0 ≤ (ε ^ 2)⁻¹ by positivity]
  have h := ofReal_variance (hid.finiteMean_pi (ι := Fin n))
  rw [evariance_eq_lintegral_ofReal, integral_finiteMean_pi (hid.integrable one_le_two),
    hmean, variance_finiteMean_pi hid, Fintype.card_fin, ← div_eq_inv_mul] at h
  exact h.symm.trans_le (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsq' (by positivity)))

/-- **The local minimax rate of a private mean.** For `0 < ε ≤ 1` and `n ≥ 1`, the minimax mean
squared error for the mean of a law on `[-1, 1]` from `n` noninteractive `ε`-locally private
releases is of order `min (1, 1 / (n ε²))`, with positive universal constants.
The proof uses `1 / 192` and `18` as witnesses. -/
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
