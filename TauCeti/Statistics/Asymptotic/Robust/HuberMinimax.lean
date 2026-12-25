/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Statistics.Estimation.HuberScore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Huber's minimax property

For contamination level `ε ∈ (0, 1)`, consider the gross-error neighbourhood of probability laws
`G = (1 - ε) Φ + ε H`, where `Φ` is the standard Gaussian law and `H` is a contaminating
probability law (symmetric about `0` in the location problem). Let `ψₖ(x) = max (-k) (min k x)` be
the Huber score (`TauCeti.huberScore`), where `k > 0` solves the calibration equation

`2 φ(k) / k - 2 Φ(-k) = ε / (1 - ε)`

with `φ = gaussianPDFReal 0 1` and `Φ = cdf (gaussianReal 0 1)`. This equation has a unique
positive solution `k` (`TauCeti.existsUnique_huber_cutoff`).

The associated least favourable density `g₀` (`TauCeti.huberLeastFavorableDensity`) agrees with
`(1 - ε) φ(x)` on `[-k, k]` and decays exponentially as `(1 - ε) φ(k) exp(k² - k |x|)` outside
`[-k, k]`. Its distribution `G₀` (`TauCeti.huberLeastFavorableMeasure`) is a symmetric probability
measure of the form `(1 - ε) Φ + ε H₀` with `H₀` symmetric and carried by `{|x| > k}`
(`TauCeti.exists_contamination_huberLeastFavorableMeasure`), and `ψₖ` is its score
`-(log g₀)'` (`TauCeti.hasDerivAt_log_huberLeastFavorableDensity`).

Together, `TauCeti.huber_minimax` and `TauCeti.huber_minimax_le_of_absolutelyContinuous` establish
Huber's saddle-point property for the asymptotic variance functional
`V(ψ, G) = ∫ ψ² dG / (∫ ψ' dG)²`: at `ψ = ψₖ`, `G₀` maximizes `∫ ψₖ² dG / G((-k, k))²` over all
contaminations `G = (1 - ε) Φ + ε H`, attaining `1 / I(G₀) = (∫ ψₖ² dG₀)⁻¹`, while at `G = G₀`,
every locally absolutely continuous score `ψ ∈ L²(G₀)` with `∫ ψ' dG₀ ≠ 0` has
`∫ ψ² dG₀ / (∫ ψ' dG₀)² ≥ (∫ ψₖ² dG₀)⁻¹`.

## Main definitions

* `TauCeti.huberLeastFavorableDensity ε k`: the Huber least favourable density `g₀`.
* `TauCeti.huberLeastFavorableMeasure ε k`: the measure `G₀` with density `g₀`.

## Main results

* `TauCeti.existsUnique_huber_cutoff`: for `ε ∈ (0, 1)`, there is a unique `k > 0` solving
  `2 φ(k) / k - 2 Φ(-k) = ε / (1 - ε)`.
* `TauCeti.hasDerivAt_log_huberLeastFavorableDensity`: `(log g₀)' = -ψₖ`.
* `TauCeti.isProbabilityMeasure_huberLeastFavorableMeasure`: `G₀` is a probability measure under
  the calibration equation.
* `TauCeti.exists_contamination_huberLeastFavorableMeasure`: `G₀ = (1 - ε) Φ + ε H₀` for a
  symmetric probability measure `H₀` with `H₀ (Icc (-k) k) = 0`.
* `TauCeti.integral_deriv_huberLeastFavorableMeasure`: integration by parts `∫ ψ' dG₀ = ∫ ψ ψₖ dG₀`.
* `TauCeti.integral_sq_huberScore_huberLeastFavorableMeasure`: `∫ ψₖ² dG₀ = G₀((-k, k))`.
* `TauCeti.huber_minimax`: upper half of the saddle point,
  `V(ψₖ, (1 - ε) Φ + ε H) ≤ V(ψₖ, G₀) = (∫ ψₖ² dG₀)⁻¹`.
* `TauCeti.huber_minimax_le_of_absolutelyContinuous`: lower half of the saddle point,
  `(∫ ψₖ² dG₀)⁻¹ ≤ ∫ ψ² dG₀ / (∫ ψ' dG₀)²`.

## References

* P. J. Huber, *Robust estimation of a location parameter*, Ann. Math. Statist. 35 (1964),
  73–101.
* J. Jurečková and P. K. Sen, *Robust Statistical Procedures: Asymptotics and Interrelations*,
  Wiley, 1996, §2.4, (2.4.9)–(2.4.16), pp. 32–36.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal

namespace TauCeti

/-- The density of Huber's least favourable distribution for contamination level `ε` and clipping
threshold `k`: `(1 - ε) φ(x)` for `|x| ≤ k` and `(1 - ε) φ(k) exp(k² - k |x|)` for `|x| > k`,
where `φ = gaussianPDFReal 0 1` is the standard Gaussian density. -/
def huberLeastFavorableDensity (ε k x : ℝ) : ℝ :=
  (1 - ε) * if |x| ≤ k then gaussianPDFReal 0 1 x
    else gaussianPDFReal 0 1 k * Real.exp (k ^ 2 - k * |x|)

/-- Huber's least favourable distribution `G₀` on `ℝ` for contamination level `ε` and clipping
threshold `k`: the measure with density `huberLeastFavorableDensity ε k` with respect to Lebesgue
measure. -/
def huberLeastFavorableMeasure (ε k : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (huberLeastFavorableDensity ε k x)

/-- Unfolding lemma for `TauCeti.huberLeastFavorableDensity`. -/
theorem huberLeastFavorableDensity_def (ε k x : ℝ) :
    huberLeastFavorableDensity ε k x =
      (1 - ε) * if |x| ≤ k then gaussianPDFReal 0 1 x
        else gaussianPDFReal 0 1 k * Real.exp (k ^ 2 - k * |x|) :=
  (rfl)

/-- Unfolding lemma for `TauCeti.huberLeastFavorableMeasure`. -/
theorem huberLeastFavorableMeasure_def (ε k : ℝ) :
    huberLeastFavorableMeasure ε k =
      volume.withDensity fun x ↦ ENNReal.ofReal (huberLeastFavorableDensity ε k x) :=
  (rfl)

/-- On `[-k, k]`, the Huber least favourable density agrees with `(1 - ε) φ(x)`. -/
theorem huberLeastFavorableDensity_of_abs_le {ε k x : ℝ} (hx : |x| ≤ k) :
    huberLeastFavorableDensity ε k x = (1 - ε) * gaussianPDFReal 0 1 x := by
  simp [huberLeastFavorableDensity, hx]

/-- Outside `[-k, k]`, the Huber least favourable density has exponential tails
`(1 - ε) φ(k) exp(k² - k |x|)`. -/
theorem huberLeastFavorableDensity_of_lt_abs {ε k x : ℝ} (hx : k < |x|) :
    huberLeastFavorableDensity ε k x =
      (1 - ε) * (gaussianPDFReal 0 1 k * Real.exp (k ^ 2 - k * |x|)) := by
  simp [huberLeastFavorableDensity, not_le.2 hx]

/-- The Huber least favourable density is an even function. -/
@[simp]
theorem huberLeastFavorableDensity_neg (ε k x : ℝ) :
    huberLeastFavorableDensity ε k (-x) = huberLeastFavorableDensity ε k x := by
  simp only [huberLeastFavorableDensity, abs_neg]
  split_ifs
  · congr 1
    simp [gaussianPDFReal]
  · rfl

/-- For `ε < 1`, the Huber least favourable density is strictly positive everywhere. -/
theorem huberLeastFavorableDensity_pos {ε : ℝ} (hε : ε < 1) (k x : ℝ) :
    0 < huberLeastFavorableDensity ε k x := by
  unfold huberLeastFavorableDensity
  refine mul_pos (sub_pos.2 hε) ?_
  split_ifs
  · exact gaussianPDFReal_pos 0 1 x one_ne_zero
  · exact mul_pos (gaussianPDFReal_pos 0 1 k one_ne_zero) (Real.exp_pos _)

/-- For `ε ≤ 1`, the Huber least favourable density is nonnegative everywhere. -/
theorem huberLeastFavorableDensity_nonneg {ε : ℝ} (hε : ε ≤ 1) (k x : ℝ) :
    0 ≤ huberLeastFavorableDensity ε k x := by
  unfold huberLeastFavorableDensity
  refine mul_nonneg (sub_nonneg.2 hε) ?_
  split_ifs
  · exact gaussianPDFReal_nonneg 0 1 x
  · exact mul_nonneg (gaussianPDFReal_nonneg 0 1 k) (Real.exp_nonneg _)

/-- For `ε ≥ 1`, the Huber least favourable measure is zero. -/
theorem huberLeastFavorableMeasure_of_one_le {ε : ℝ} (hε : 1 ≤ ε) (k : ℝ) :
    huberLeastFavorableMeasure ε k = 0 := by
  rw [huberLeastFavorableMeasure_def]
  have h0 : ∀ x, ENNReal.ofReal (huberLeastFavorableDensity ε k x) = 0 := fun x ↦ by
    refine ENNReal.ofReal_eq_zero.2 ?_
    unfold huberLeastFavorableDensity
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hε) ?_
    split_ifs
    · exact gaussianPDFReal_nonneg 0 1 x
    · exact mul_nonneg (gaussianPDFReal_nonneg 0 1 k) (Real.exp_nonneg _)
  simp [h0]

/-- The negative Huber log-density potential `F(x) = -x²/2` for `|x| ≤ k` and `k²/2 - k |x|` for
`|x| > k`. -/
private def huberPotential (k x : ℝ) : ℝ :=
  if |x| ≤ k then -x ^ 2 / 2 else k ^ 2 / 2 - k * |x|

private theorem huberLeastFavorableDensity_eq_mul_exp (ε k x : ℝ) :
    huberLeastFavorableDensity ε k x =
      (1 - ε) * (√(2 * π))⁻¹ * Real.exp (huberPotential k x) := by
  unfold huberLeastFavorableDensity huberPotential
  split_ifs
  · simp [gaussianPDFReal, mul_assoc, neg_div]
  · simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc ((√(2 * π))⁻¹), ← Real.exp_add, ← mul_assoc (1 - ε)]
    congr 2
    ring

private theorem huberPotential_eq_neg_integral {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    huberPotential k x = -∫ t in (0 : ℝ)..x, huberScore k t := by
  have hint (a b : ℝ) : IntervalIntegrable (huberScore k) volume a b :=
    (continuous_huberScore k).intervalIntegrable a b
  have hmid {a b : ℝ} (ha : |a| ≤ k) (hb : |b| ≤ k) :
      ∫ t in a..b, huberScore k t = (b ^ 2 - a ^ 2) / 2 := by
    have hcongr : ∫ t in a..b, huberScore k t = ∫ t in a..b, t :=
      intervalIntegral.integral_congr fun t ht ↦ huberScore_of_abs_le (abs_le.2 ⟨by
        have := (abs_le.1 ha).1; have := (abs_le.1 hb).1; exact le_trans (le_min ‹_› ‹_›) ht.1,
        by have := (abs_le.1 ha).2; have := (abs_le.1 hb).2; exact le_trans ht.2 (max_le ‹_› ‹_›)⟩)
    rw [hcongr, integral_id]
  unfold huberPotential
  rcases le_or_gt |x| k with hle | hgt
  · simp only [hle, ↓reduceIte]
    rw [hmid (by simpa using hk) hle]
    ring
  · simp only [not_le.2 hgt, ↓reduceIte]
    rcases le_total 0 x with hx | hx
    · have hxk : k ≤ x := le_of_lt (by rwa [abs_of_nonneg hx] at hgt)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 k) (hint k x),
        hmid (by simpa using hk) (by rw [abs_of_nonneg hk])]
      have htail : ∫ t in k..x, huberScore k t = k * (x - k) := by
        rw [intervalIntegral.integral_congr fun t ht ↦ huberScore_of_ge hk
            (by rw [uIcc_of_le hxk] at ht; exact ht.1),
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [htail, abs_of_nonneg hx]
      ring
    · have hxk : x ≤ -k := by have := abs_of_nonpos hx; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (-k)) (hint (-k) x),
        hmid (by simpa using hk) (by rw [abs_neg, abs_of_nonneg hk])]
      have htail : ∫ t in (-k)..x, huberScore k t = (-k) * (x - (-k)) := by
        rw [intervalIntegral.integral_congr fun t ht ↦ huberScore_of_le_neg
            (by rw [uIcc_of_ge hxk] at ht; exact ht.2),
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [htail, abs_of_nonpos hx]
      ring

private theorem hasDerivAt_huberPotential {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    HasDerivAt (huberPotential k) (-huberScore k x) x := by
  have h := (intervalIntegral.integral_hasDerivAt_right
    ((continuous_huberScore k).intervalIntegrable 0 x)
    ((continuous_huberScore k).stronglyMeasurableAtFilter _ _)
    (continuous_huberScore k).continuousAt).neg
  exact h.congr_of_eventuallyEq (.of_forall (huberPotential_eq_neg_integral hk))

/-- The derivative of Huber's least favourable density is `g₀'(x) = -ψₖ(x) g₀(x)`. -/
theorem hasDerivAt_huberLeastFavorableDensity (ε : ℝ) {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    HasDerivAt (huberLeastFavorableDensity ε k)
      (-huberScore k x * huberLeastFavorableDensity ε k x) x := by
  have h := ((hasDerivAt_huberPotential hk x).exp).const_mul ((1 - ε) * (√(2 * π))⁻¹)
  refine (h.congr_of_eventuallyEq
    (.of_forall (huberLeastFavorableDensity_eq_mul_exp ε k))).congr_deriv ?_
  rw [huberLeastFavorableDensity_eq_mul_exp]
  ring

/-- The Huber score `ψₖ` is the score `-(log g₀)'` of Huber's least favourable density. -/
theorem hasDerivAt_log_huberLeastFavorableDensity {ε k : ℝ} (hε : ε < 1) (hk : 0 ≤ k) (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (huberLeastFavorableDensity ε k y)) (-huberScore k x) x := by
  have hpos := (huberLeastFavorableDensity_pos hε k x).ne'
  convert (hasDerivAt_huberLeastFavorableDensity ε hk x).log hpos using 1
  field_simp

/-- The Huber least favourable density is continuous for `k ≥ 0`. -/
@[fun_prop]
theorem continuous_huberLeastFavorableDensity (ε : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Continuous (huberLeastFavorableDensity ε k) :=
  continuous_iff_continuousAt.2 fun x ↦
    (hasDerivAt_huberLeastFavorableDensity ε hk x).continuousAt

/-- The Huber least favourable density is measurable. -/
@[fun_prop]
theorem measurable_huberLeastFavorableDensity (ε k : ℝ) :
    Measurable (huberLeastFavorableDensity ε k) := by
  unfold huberLeastFavorableDensity
  exact measurable_const.mul (Measurable.ite (measurableSet_le continuous_abs.measurable
    measurable_const) (measurable_gaussianPDFReal 0 1) (by fun_prop))

/-- The Huber least favourable measure is symmetric about `0`. -/
@[simp]
theorem huberLeastFavorableMeasure_map_neg (ε k : ℝ) :
    (huberLeastFavorableMeasure ε k).map Neg.neg = huberLeastFavorableMeasure ε k := by
  rw [huberLeastFavorableMeasure_def]
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).withDensity_comp
    (measurable_huberLeastFavorableDensity ε k).ennreal_ofReal.aemeasurable).map_eq
  simpa [Function.comp_def, huberLeastFavorableDensity_neg] using h

/-- Integration against Huber's least favourable measure equals Lebesgue integration weighted by
`huberLeastFavorableDensity ε k` for `ε ≤ 1`. -/
theorem integral_huberLeastFavorableMeasure {ε : ℝ} (hε : ε ≤ 1) (k : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂huberLeastFavorableMeasure ε k =
      ∫ x, f x * huberLeastFavorableDensity ε k x := by
  rw [huberLeastFavorableMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_huberLeastFavorableDensity ε k).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (huberLeastFavorableDensity_nonneg hε k x), smul_eq_mul, mul_comm]

/-- On `(-k, k)`, the mass of Huber's least favourable measure equals `(1 - ε)` times the standard
Gaussian mass of `(-k, k)`. -/
theorem measureReal_Ioo_huberLeastFavorableMeasure {ε : ℝ} (hε : ε ≤ 1) (k : ℝ) :
    (huberLeastFavorableMeasure ε k).real (Ioo (-k) k) =
      (1 - ε) * (gaussianReal 0 1).real (Ioo (-k) k) := by
  rw [huberLeastFavorableMeasure_def, measureReal_def,
    withDensity_apply _ measurableSet_Ioo]
  have hcongr : ∫⁻ x in Ioo (-k) k, ENNReal.ofReal (huberLeastFavorableDensity ε k x) =
      ENNReal.ofReal (1 - ε) * ∫⁻ x in Ioo (-k) k, ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [← lintegral_const_mul _ (measurable_gaussianPDFReal 0 1).ennreal_ofReal]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [huberLeastFavorableDensity_of_abs_le (abs_le.2 ⟨hx.1.le, hx.2.le⟩),
      ENNReal.ofReal_mul (sub_nonneg.2 hε)]
  rw [hcongr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hε)]
  congr 1
  rw [measureReal_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Ioo]
  simp [gaussianPDF_def]

/-- For `ε < 1` and `k > 0`, Huber's least favourable measure gives strictly positive mass to
`(-k, k)`. -/
theorem measureReal_Ioo_huberLeastFavorableMeasure_pos {ε k : ℝ} (hε : ε < 1) (hk : 0 < k) :
    0 < (huberLeastFavorableMeasure ε k).real (Ioo (-k) k) := by
  rw [measureReal_Ioo_huberLeastFavorableMeasure hε.le k]
  refine mul_pos (sub_pos.2 hε) ?_
  rw [Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
    Subset.rfl Ioo_subset_Icc_self]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
  exact sub_pos.2 (Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith))

private theorem huberLeastFavorableDensity_eqOn_Ioi (ε : ℝ) {k : ℝ} (hk : 0 < k) :
    EqOn (huberLeastFavorableDensity ε k)
      (fun x ↦ (1 - ε) * gaussianPDFReal 0 1 k * Real.exp (k ^ 2) * Real.exp (-k * x)) (Ioi k) := by
  intro x (hx : k < x)
  have hxpos : 0 < x := hk.trans hx
  rw [huberLeastFavorableDensity_of_lt_abs (by rwa [abs_of_pos hxpos]), abs_of_pos hxpos]
  dsimp only
  rw [show k ^ 2 - k * x = k ^ 2 + -k * x by ring, Real.exp_add]
  ring

private theorem integral_Ioi_huberLeastFavorableDensity (ε : ℝ) {k : ℝ} (hk : 0 < k) :
    ∫ x in Ioi k, huberLeastFavorableDensity ε k x =
      (1 - ε) * gaussianPDFReal 0 1 k / k := by
  rw [setIntegral_congr_fun measurableSet_Ioi (huberLeastFavorableDensity_eqOn_Ioi ε hk),
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hk) k,
    neg_mul, neg_div_neg_eq, mul_div_assoc', mul_assoc ((1 - ε) * gaussianPDFReal 0 1 k),
    ← Real.exp_add, show k ^ 2 + -(k * k) = 0 by ring, Real.exp_zero, mul_one]

/-- For `k > 0`, Huber's least favourable density is integrable on `ℝ`. -/
theorem integrable_huberLeastFavorableDensity (ε : ℝ) {k : ℝ} (hk : 0 < k) :
    Integrable (huberLeastFavorableDensity ε k) := by
  have hIoi : IntegrableOn (huberLeastFavorableDensity ε k) (Ioi k) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hk) k).const_mul _)
      (huberLeastFavorableDensity_eqOn_Ioi ε hk).symm measurableSet_Ioi
  have hIio : IntegrableOn (huberLeastFavorableDensity ε k) (Iio (-k)) := by
    have heq : EqOn (huberLeastFavorableDensity ε k)
        (fun x ↦ (1 - ε) * gaussianPDFReal 0 1 k * Real.exp (k ^ 2) * Real.exp (k * x))
        (Iio (-k)) := fun x (hx : x < -k) ↦ by
      have hxneg : x < 0 := hx.trans (neg_lt_zero.2 hk)
      rw [huberLeastFavorableDensity_of_lt_abs (by rw [abs_of_neg hxneg]; linarith),
        abs_of_neg hxneg]
      dsimp only
      rw [show k ^ 2 - k * -x = k ^ 2 + k * x by ring, Real.exp_add]
      ring
    exact IntegrableOn.congr_fun
      (((integrableOn_exp_mul_Iic hk (-k)).mono_set Iio_subset_Iic_self).const_mul _)
      heq.symm measurableSet_Iio
  have hIcc : IntegrableOn (huberLeastFavorableDensity ε k) (Icc (-k) k) :=
    (continuous_huberLeastFavorableDensity ε hk.le).continuousOn.integrableOn_Icc
  have hIic : IntegrableOn (huberLeastFavorableDensity ε k) (Iic k) := by
    rw [← Iio_union_Icc_eq_Iic (by linarith : -k ≤ k)]
    exact hIio.union hIcc
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := k)]
  exact hIic.union hIoi

/-- For `k > 0`, the total integral of Huber's least favourable density is
`(1 - ε) (1 - 2 Φ(-k) + 2 φ(k) / k)`. -/
theorem integral_huberLeastFavorableDensity (ε : ℝ) {k : ℝ} (hk : 0 < k) :
    ∫ x, huberLeastFavorableDensity ε k x =
      (1 - ε) * (1 - 2 * cdf (gaussianReal 0 1) (-k) + 2 * gaussianPDFReal 0 1 k / k) := by
  have hint := integrable_huberLeastFavorableDensity ε hk
  have hIoi := integral_Ioi_huberLeastFavorableDensity ε hk
  have hIio : ∫ x in Iio (-k), huberLeastFavorableDensity ε k x =
      (1 - ε) * gaussianPDFReal 0 1 k / k := by
    rw [← integral_Iic_eq_integral_Iio, ← hIoi, ← integral_comp_neg_Ioi]
    simp [huberLeastFavorableDensity_neg]
  have hIcc : ∫ x in Icc (-k) k, huberLeastFavorableDensity ε k x =
      (1 - ε) * (1 - 2 * cdf (gaussianReal 0 1) (-k)) := by
    have heq : EqOn (huberLeastFavorableDensity ε k) (fun x ↦ (1 - ε) * gaussianPDFReal 0 1 x)
        (Icc (-k) k) := fun x hx ↦
      huberLeastFavorableDensity_of_abs_le (abs_le.2 hx)
    rw [setIntegral_congr_fun measurableSet_Icc heq, integral_const_mul,
      ← Probability.measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero,
      Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
        Ioo_subset_Icc_self Subset.rfl]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
      Probability.cdf_gaussianReal_zero_one_neg]
    ring
  have hsplit : ∫ x, huberLeastFavorableDensity ε k x =
      (∫ x in Iio (-k), huberLeastFavorableDensity ε k x) +
        (∫ x in Icc (-k) k, huberLeastFavorableDensity ε k x) +
        ∫ x in Ioi k, huberLeastFavorableDensity ε k x := by
    rw [← integral_add_compl measurableSet_Iic hint, compl_Iic,
      ← Iio_union_Icc_eq_Iic (by linarith : -k ≤ k),
      setIntegral_union (disjoint_left.2 fun x hx1 hx2 ↦ by
        simp only [mem_Iio, mem_Icc] at hx1 hx2; linarith)
        measurableSet_Icc hint.integrableOn hint.integrableOn]
  rw [hsplit, hIio, hIcc, hIoi]
  ring

/-- For `k > 0`, Huber's least favourable measure is finite. -/
theorem isFiniteMeasure_huberLeastFavorableMeasure (ε : ℝ) {k : ℝ} (hk : 0 < k) :
    IsFiniteMeasure (huberLeastFavorableMeasure ε k) := by
  constructor
  rw [huberLeastFavorableMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_)
    (integrable_huberLeastFavorableDensity ε hk).hasFiniteIntegral
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- The Huber calibration equation with `k > 0` forces `ε ∈ (0, 1)`. -/
theorem mem_Ioo_of_huber_cutoff_eq {ε k : ℝ} (hk : 0 < k)
    (hkeq : 2 * gaussianPDFReal 0 1 k / k - 2 * cdf (gaussianReal 0 1) (-k) = ε / (1 - ε)) :
    ε ∈ Ioo 0 1 := by
  have hmills := Probability.one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div hk
  rw [← Probability.cdf_gaussianReal_zero_one_neg] at hmills
  have hpos : 0 < ε / (1 - ε) := by
    rw [← hkeq, mul_div_assoc]
    linarith
  by_contra hnot
  rw [mem_Ioo, not_and_or] at hnot
  rcases hnot with hle | hge
  · push Not at hle
    exact hpos.not_ge (div_nonpos_of_nonpos_of_nonneg hle (by linarith))
  · push Not at hge
    rcases hge.eq_or_lt with rfl | hgt
    · simp at hpos
    · exact hpos.not_ge (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

private theorem hasDerivAt_huberCutoffFn {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun t ↦ 2 * gaussianPDFReal 0 1 t / t - 2 * cdf (gaussianReal 0 1) (-t))
      (-2 * gaussianPDFReal 0 1 k / k ^ 2) k := by
  have hφ := Probability.hasDerivAt_gaussianPDFReal 0 1 k
  simp only [sub_zero, NNReal.coe_one, div_one] at hφ
  have hΦ : HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) (-t)) (-gaussianPDFReal 0 1 k) k := by
    have h1 := (Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-k)).comp k
      (hasDerivAt_neg k)
    refine h1.congr_deriv ?_
    rw [mul_neg_one]
    congr 1
    simp [gaussianPDFReal]
  have hdiv : HasDerivAt (fun t ↦ 2 * gaussianPDFReal 0 1 t / t)
      ((2 * (-k * gaussianPDFReal 0 1 k) * k - 2 * gaussianPDFReal 0 1 k * 1) / k ^ 2) k :=
    (hφ.const_mul 2).fun_div (hasDerivAt_id k) hk.ne'
  refine (hdiv.fun_sub (hΦ.const_mul 2)).congr_deriv ?_
  field_simp [hk.ne']
  ring

private theorem tendsto_huberCutoffFn_nhdsGT_zero :
    Tendsto (fun k ↦ 2 * gaussianPDFReal 0 1 k / k - 2 * cdf (gaussianReal 0 1) (-k))
      (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun k ↦ 2 * gaussianPDFReal 0 1 k / k) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    refine Tendsto.pos_mul_atTop (mul_pos zero_lt_two (gaussianPDFReal_pos 0 1 0 one_ne_zero)) ?_
      tendsto_inv_nhdsGT_zero
    exact (((Probability.hasDerivAt_gaussianPDFReal 0 1 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).const_mul 2)
  have h2 : Tendsto (fun k ↦ 2 * cdf (gaussianReal 0 1) (-k)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun k : ℝ ↦ cdf (gaussianReal 0 1) (-k)) 0 := by
      have h0 : ContinuousAt (cdf (gaussianReal 0 1)) (-(0 : ℝ)) := by
        simpa using (Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).continuousAt
      exact h0.comp continuous_neg.continuousAt
    simpa [Probability.cdf_gaussianReal_self 0 one_ne_zero] using
      (hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul 2
  exact Tendsto.atTop_add h1 h2.neg

private theorem tendsto_huberCutoffFn_atTop :
    Tendsto (fun k ↦ 2 * gaussianPDFReal 0 1 k / k - 2 * cdf (gaussianReal 0 1) (-k))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun k ↦ 2 * gaussianPDFReal 0 1 k / k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k ↦ 2 * (√(2 * π))⁻¹ / k) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos zero_lt_two
        (gaussianPDFReal_pos 0 1 k one_ne_zero)) hk)]
      gcongr
      rw [gaussianPDFReal]
      simpa using mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
          (by positivity)))
    · simpa using tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun k ↦ 2 * cdf (gaussianReal 0 1) (-k)) atTop (𝓝 0) := by
    simpa using ((tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot).const_mul 2
  simpa using h1.sub h2

/-- **Existence and uniqueness of Huber's clipping threshold.** For every contamination level
`ε ∈ (0, 1)`, there is a unique `k > 0` solving `2 φ(k) / k - 2 Φ(-k) = ε / (1 - ε)`. -/
theorem existsUnique_huber_cutoff {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∃! k : ℝ, 0 < k ∧
      2 * gaussianPDFReal 0 1 k / k - 2 * cdf (gaussianReal 0 1) (-k) = ε / (1 - ε) := by
  let h : ℝ → ℝ := fun k ↦ 2 * gaussianPDFReal 0 1 k / k - 2 * cdf (gaussianReal 0 1) (-k)
  have hcont : ContinuousOn h (Ioi 0) :=
    fun k hk ↦ (hasDerivAt_huberCutoffFn hk).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn h (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun k hk ↦ by
      rw [interior_Ioi] at hk
      rw [(hasDerivAt_huberCutoffFn hk).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
        (gaussianPDFReal_pos 0 1 k one_ne_zero)) (pow_pos hk 2)
  have htarget : 0 < ε / (1 - ε) := div_pos hε.1 (sub_pos.2 hε.2)
  obtain ⟨a, ha, ha0⟩ := ((tendsto_huberCutoffFn_nhdsGT_zero.eventually
    (eventually_gt_atTop (ε / (1 - ε)))).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hab⟩ := ((tendsto_huberCutoffFn_atTop.eventually
    (Iio_mem_nhds htarget)).and (eventually_gt_atTop a)).exists
  obtain ⟨k, hkIcc, hkeq⟩ := intermediate_value_Icc' hab.le
    (hcont.mono ((Icc_subset_Ioi_iff hab.le).2 ha0)) ⟨hb.le, ha.le⟩
  have hkpos : 0 < k := lt_of_lt_of_le ha0 hkIcc.1
  exact ⟨k, ⟨hkpos, hkeq⟩, fun k' ⟨hk'pos, hk'eq⟩ ↦
    hanti.injOn hk'pos hkpos (hk'eq.trans hkeq.symm)⟩

/-- Under the calibration equation, Huber's least favourable measure is a probability measure. -/
theorem isProbabilityMeasure_huberLeastFavorableMeasure {ε k : ℝ} (hk : 0 < k)
    (hkeq : 2 * gaussianPDFReal 0 1 k / k - 2 * cdf (gaussianReal 0 1) (-k) = ε / (1 - ε)) :
    IsProbabilityMeasure (huberLeastFavorableMeasure ε k) := by
  have hε := mem_Ioo_of_huber_cutoff_eq hk hkeq
  constructor
  rw [huberLeastFavorableMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_huberLeastFavorableDensity ε hk)
      (.of_forall (huberLeastFavorableDensity_nonneg hε.2.le k)),
    integral_huberLeastFavorableDensity ε hk]
  have h1 :
      (1 - ε) * (1 - 2 * cdf (gaussianReal 0 1) (-k) + 2 * gaussianPDFReal 0 1 k / k) = 1 := by
    have hne : 1 - ε ≠ 0 := (sub_pos.2 hε.2).ne'
    have : 1 - 2 * cdf (gaussianReal 0 1) (-k) + 2 * gaussianPDFReal 0 1 k / k =
        1 + ε / (1 - ε) := by linarith
    rw [this]
    field_simp
    ring
  rw [h1, ENNReal.ofReal_one]

/-- The contaminating density `h₀` realizing `G₀ = (1 - ε) Φ + ε H₀`. -/
private def huberContaminationDensity (ε k x : ℝ) : ℝ :=
  if |x| ≤ k then 0
  else (1 - ε) / ε * (gaussianPDFReal 0 1 k * Real.exp (k ^ 2 - k * |x|) - gaussianPDFReal 0 1 x)

private theorem huberContaminationDensity_nonneg {ε : ℝ} (hε : ε ∈ Ioo 0 1) (k x : ℝ) :
    0 ≤ huberContaminationDensity ε k x := by
  unfold huberContaminationDensity
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (div_nonneg (sub_pos.2 hε.2).le hε.1.le) (sub_nonneg.2 ?_)
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : 0 ≤ (|x| - k) ^ 2 / 2 := by positivity
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    linarith

private theorem huberLeastFavorableMeasure_eq_add_contamination {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    (k : ℝ) :
    huberLeastFavorableMeasure ε k =
      ENNReal.ofReal (1 - ε) • gaussianReal 0 1 +
        ENNReal.ofReal ε • volume.withDensity fun x ↦
          ENNReal.ofReal (huberContaminationDensity ε k x) := by
  have hh₀_meas : Measurable (huberContaminationDensity ε k) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
      (by fun_prop)
  have hh₀_eq : ∀ x, huberLeastFavorableDensity ε k x =
      (1 - ε) * gaussianPDFReal 0 1 x + ε * huberContaminationDensity ε k x := fun x ↦ by
    unfold huberContaminationDensity huberLeastFavorableDensity
    split_ifs
    · ring
    · field_simp [hε.1.ne']
      ring
  rw [huberLeastFavorableMeasure_def, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  ext s hs
  simp only [add_apply, smul_apply, smul_eq_mul, withDensity_apply _ hs, gaussianPDF_def]
  rw [← lintegral_const_mul _ (measurable_gaussianPDFReal 0 1).ennreal_ofReal,
    ← lintegral_const_mul _ hh₀_meas.ennreal_ofReal,
    ← lintegral_add_left ((measurable_gaussianPDFReal 0 1).ennreal_ofReal.const_mul _)]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [hh₀_eq x, ENNReal.ofReal_add (mul_nonneg (sub_pos.2 hε.2).le (gaussianPDFReal_nonneg 0 1 x))
    (mul_nonneg hε.1.le (huberContaminationDensity_nonneg hε k x)),
    ENNReal.ofReal_mul (sub_pos.2 hε.2).le, ENNReal.ofReal_mul hε.1.le]

/-- **Contamination representation of Huber's least favourable law.** Under the calibration
equation, `G₀ = (1 - ε) Φ + ε H₀` for a symmetric probability measure `H₀` carried by `{|x| > k}`
(`H₀ (Icc (-k) k) = 0`). -/
theorem exists_contamination_huberLeastFavorableMeasure {ε k : ℝ} (hk : 0 < k)
    (hkeq : 2 * gaussianPDFReal 0 1 k / k - 2 * cdf (gaussianReal 0 1) (-k) = ε / (1 - ε)) :
    ∃ H₀ : Measure ℝ, IsProbabilityMeasure H₀ ∧ H₀.map Neg.neg = H₀ ∧
      H₀ (Icc (-k) k) = 0 ∧
      huberLeastFavorableMeasure ε k =
        ENNReal.ofReal (1 - ε) • gaussianReal 0 1 + ENNReal.ofReal ε • H₀ := by
  have hε := mem_Ioo_of_huber_cutoff_eq hk hkeq
  let H₀ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (huberContaminationDensity ε k x)
  have hdecomp := huberLeastFavorableMeasure_eq_add_contamination hε k
  have hh₀_meas : Measurable (huberContaminationDensity ε k) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
      (by fun_prop)
  have hH₀_prob : IsProbabilityMeasure H₀ := by
    have := isProbabilityMeasure_huberLeastFavorableMeasure hk hkeq
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ univ) hdecomp
    simp only [measure_univ, add_apply, smul_apply, smul_eq_mul, mul_one] at h1
    constructor
    have hsum : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
      rw [← ENNReal.ofReal_add (sub_pos.2 hε.2).le hε.1.le]; simp
    have hmul : ENNReal.ofReal ε * H₀ univ = ENNReal.ofReal ε * 1 := by
      rw [mul_one]
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h1.symm.trans hsum.symm)
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hε.1).ne' ENNReal.ofReal_ne_top).1 hmul
  have hH₀_symm : H₀.map Neg.neg = H₀ := by
    have heven : ∀ x, huberContaminationDensity ε k (-x) = huberContaminationDensity ε k x := by
      intro x
      unfold huberContaminationDensity
      rw [abs_neg]
      split_ifs
      · rfl
      · congr 2
        simp [gaussianPDFReal]
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).withDensity_comp
      hh₀_meas.ennreal_ofReal.aemeasurable).map_eq
    simpa [H₀, Function.comp_def, heven] using h
  have hH₀_zero : H₀ (Icc (-k) k) = 0 := by
    rw [withDensity_apply _ measurableSet_Icc]
    refine (setLIntegral_congr_fun measurableSet_Icc (g := 0) fun x hx ↦ ?_).trans lintegral_zero
    simp only [huberContaminationDensity, abs_le.2 hx, ↓reduceIte, ENNReal.ofReal_zero,
      Pi.zero_apply]
  exact ⟨H₀, hH₀_prob, hH₀_symm, hH₀_zero, hdecomp⟩

/-- **Integration by parts against Huber's least favourable measure.** For every `k ≥ 0` and every
locally absolutely continuous `ψ` with `ψ` and `deriv ψ` integrable under `G₀`,
`∫ ψ' dG₀ = ∫ ψ ψₖ dG₀`. -/
theorem integral_deriv_huberLeastFavorableMeasure (ε : ℝ) {k : ℝ} (hk : 0 ≤ k) {ψ : ℝ → ℝ}
    (hψac : ∀ a b, AbsolutelyContinuousOnInterval ψ a b)
    (hψ : Integrable ψ (huberLeastFavorableMeasure ε k))
    (hψ' : Integrable (deriv ψ) (huberLeastFavorableMeasure ε k)) :
    ∫ x, deriv ψ x ∂huberLeastFavorableMeasure ε k =
      ∫ x, ψ x * huberScore k x ∂huberLeastFavorableMeasure ε k := by
  rcases le_or_gt 1 ε with hε | hε
  · simp [huberLeastFavorableMeasure_of_one_le hε]
  set g₀ := huberLeastFavorableDensity ε k
  have hg₀_deriv : deriv g₀ = fun x ↦ -huberScore k x * g₀ x :=
    funext fun x ↦ (hasDerivAt_huberLeastFavorableDensity ε hk x).deriv
  have hg₀_ac : ∀ a b, AbsolutelyContinuousOnInterval g₀ a b := fun a b ↦ by
    have hcont : Continuous (deriv g₀) := by
      rw [hg₀_deriv]
      exact (continuous_huberScore k).neg.mul (continuous_huberLeastFavorableDensity ε hk)
    exact (contDiff_one_iff_deriv.2 ⟨fun x ↦
      (hasDerivAt_huberLeastFavorableDensity ε hk x).differentiableAt,
      hcont⟩).contDiffOn.absolutelyContinuousOnInterval
  have htoInt {f : ℝ → ℝ} :
      Integrable f (huberLeastFavorableMeasure ε k) ↔ Integrable (fun x ↦ f x * g₀ x) := by
    rw [huberLeastFavorableMeasure_def, integrable_withDensity_iff_integrable_smul'
      (measurable_huberLeastFavorableDensity ε k).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integrable_congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (huberLeastFavorableDensity_nonneg hε.le k x), smul_eq_mul, mul_comm]
  have hψcont : Continuous ψ := continuous_iff_continuousAt.2 fun x ↦
    (hψac (x - 1) (x + 1)).continuousOn.continuousAt
      (by rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith))
  have hψg : Integrable (fun x ↦ ψ x * g₀ x) := htoInt.1 hψ
  have hψ'g : Integrable (fun x ↦ deriv ψ x * g₀ x) := htoInt.1 hψ'
  have hψg' : Integrable (fun x ↦ ψ x * deriv g₀ x) := by
    refine (hψg.norm.const_mul k).mono'
      (hψcont.aestronglyMeasurable.mul (by
        rw [hg₀_deriv]
        exact ((continuous_huberScore k).neg.mul
          (continuous_huberLeastFavorableDensity ε hk)).aestronglyMeasurable))
      (.of_forall fun x ↦ ?_)
    rw [hg₀_deriv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      ← mul_assoc, mul_comm |ψ x| |huberScore k x|, mul_assoc, ← abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_huberScore_le hk x) (abs_nonneg _)
  have hibp := integral_mul_deriv_eq_neg_integral_deriv_mul hψac hg₀_ac hψg hψg' hψ'g
  rw [integral_huberLeastFavorableMeasure hε.le, integral_huberLeastFavorableMeasure hε.le,
    show ∫ x, ψ x * huberScore k x * g₀ x = -∫ x, ψ x * deriv g₀ x by
      rw [← integral_neg]; refine integral_congr_ae (.of_forall fun x ↦ ?_); rw [hg₀_deriv]; ring,
    hibp, neg_neg]

/-- **Fisher information identity for Huber's least favourable measure.** For every `k ≥ 0`,
`∫ ψₖ² dG₀ = G₀((-k, k))`. -/
theorem integral_sq_huberScore_huberLeastFavorableMeasure (ε : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ∫ x, huberScore k x ^ 2 ∂huberLeastFavorableMeasure ε k =
      (huberLeastFavorableMeasure ε k).real (Ioo (-k) k) := by
  rcases hk.eq_or_lt with rfl | hkpos
  · simp [huberScore_def]
  have : IsFiniteMeasure (huberLeastFavorableMeasure ε k) :=
    isFiniteMeasure_huberLeastFavorableMeasure ε hkpos
  have hac : ∀ a b, AbsolutelyContinuousOnInterval (huberScore k) a b := fun a b ↦ by
    have hlip : LipschitzWith 1 (huberScore k) := by
      have h : (huberScore k) = fun x ↦ max (-k) (min k (id x)) :=
        funext fun x ↦ huberScore_def k x
      rw [h]
      simpa using (LipschitzWith.const (-k)).max ((LipschitzWith.const k).min .id)
    exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hderiv : deriv (huberScore k) =ᵐ[huberLeastFavorableMeasure ε k]
      (Ioo (-k) k).indicator (1 : ℝ → ℝ) := by
    have hnull : huberLeastFavorableMeasure ε k ({-k, k} : Set ℝ) = 0 :=
      withDensity_absolutelyContinuous _ _ (Set.Finite.measure_zero (by simp) volume)
    filter_upwards [compl_mem_ae_iff.2 (by simpa using hnull)] with x hx
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with hlt | hgt
    · rw [indicator_of_notMem (by simp only [mem_Ioo, not_and_or]; exact Or.inl (not_lt.2 hlt.le))]
      exact ((hasDerivAt_const x (-k)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ huberScore_of_le_neg hy.le)).deriv
    · rcases lt_or_gt_of_ne hx.2 with hlt' | hgt'
      · rw [indicator_of_mem (show x ∈ Ioo (-k) k from ⟨hgt, hlt'⟩), Pi.one_apply]
        exact ((hasDerivAt_id x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt') fun y hy ↦
            huberScore_of_abs_le (abs_le.2 ⟨hy.1.le, hy.2.le⟩))).deriv
      · rw [indicator_of_notMem
          (by simp only [mem_Ioo, not_and_or]; exact Or.inr (not_lt.2 hgt'.le))]
        exact ((hasDerivAt_const x k).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt') fun y hy ↦
            huberScore_of_ge hk hy.le)).deriv
  have hψ : Integrable (huberScore k) (huberLeastFavorableMeasure ε k) :=
    Integrable.of_bound (continuous_huberScore k).aestronglyMeasurable k
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_huberScore_le hk x)
  have hψ' : Integrable (deriv (huberScore k)) (huberLeastFavorableMeasure ε k) :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).congr hderiv.symm
  have hibp := integral_deriv_huberLeastFavorableMeasure ε hk hac hψ hψ'
  simp_rw [sq]
  rw [← hibp, integral_congr_ae hderiv, integral_indicator_one measurableSet_Ioo]

/-- At Huber's least favourable law, the asymptotic variance `∫ ψₖ² dG₀ / G₀((-k, k))²` equals
`1 / I(G₀) = (∫ ψₖ² dG₀)⁻¹`. -/
theorem huber_asymptoticVariance_leastFavorable (ε : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    (∫ x, huberScore k x ^ 2 ∂huberLeastFavorableMeasure ε k) /
        ((huberLeastFavorableMeasure ε k).real (Ioo (-k) k)) ^ 2 =
      (∫ x, huberScore k x ^ 2 ∂huberLeastFavorableMeasure ε k)⁻¹ := by
  rw [← integral_sq_huberScore_huberLeastFavorableMeasure ε hk, sq, div_mul_eq_div_div]
  rcases eq_or_ne (∫ x, huberScore k x ^ 2 ∂huberLeastFavorableMeasure ε k) 0 with h0 | hne
  · simp [h0]
  · rw [div_self hne, one_div]

private theorem integral_sq_huberScore_le_leastFavorable {ε k : ℝ} (hk : 0 < k)
    (hkeq : 2 * gaussianPDFReal 0 1 k / k - 2 * cdf (gaussianReal 0 1) (-k) = ε / (1 - ε))
    (H : Measure ℝ) [IsProbabilityMeasure H] :
    ∫ x, huberScore k x ^ 2 ∂(ENNReal.ofReal (1 - ε) • gaussianReal 0 1 + ENNReal.ofReal ε • H) ≤
      ∫ x, huberScore k x ^ 2 ∂huberLeastFavorableMeasure ε k := by
  have hε := mem_Ioo_of_huber_cutoff_eq hk hkeq
  obtain ⟨H₀, hH₀prob, -, hH₀zero, hdecomp⟩ :=
    exists_contamination_huberLeastFavorableMeasure hk hkeq
  have hint_sq (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (fun x ↦ huberScore k x ^ 2) μ :=
    Integrable.of_bound (by fun_prop) (k ^ 2) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_huberScore_le hk.le x) 2)
  have hH_le : ∫ x, huberScore k x ^ 2 ∂H ≤ k ^ 2 := by
    calc ∫ x, huberScore k x ^ 2 ∂H
        ≤ ∫ _ : ℝ, k ^ 2 ∂H := integral_mono (hint_sq H) (integrable_const _) fun x ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_huberScore_le hk.le x) 2
      _ = k ^ 2 := by simp
  have hH₀_eq : ∫ x, huberScore k x ^ 2 ∂H₀ = k ^ 2 := by
    have hae : (fun x ↦ huberScore k x ^ 2) =ᵐ[H₀] fun _ ↦ k ^ 2 := by
      filter_upwards [compl_mem_ae_iff.2 (by simpa using hH₀zero)] with x hx
      rw [mem_compl_iff, mem_Icc, not_and_or] at hx
      rcases hx with hlt | hgt
      · rw [huberScore_of_le_neg (not_le.1 hlt).le, neg_sq]
      · rw [huberScore_of_ge hk.le (not_le.1 hgt).le]
    rw [integral_congr_ae hae]
    simp
  have hmix (M : Measure ℝ) [IsFiniteMeasure M] :
      ∫ x, huberScore k x ^ 2 ∂(ENNReal.ofReal (1 - ε) • gaussianReal 0 1 +
          ENNReal.ofReal ε • M) =
        (1 - ε) * (∫ x, huberScore k x ^ 2 ∂gaussianReal 0 1) +
          ε * ∫ x, huberScore k x ^ 2 ∂M := by
    rw [integral_add_measure ((hint_sq _).smul_measure ENNReal.ofReal_ne_top)
      ((hint_sq _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_pos.2 hε.2).le, ENNReal.toReal_ofReal hε.1.le,
      smul_eq_mul, smul_eq_mul]
  rw [hmix H, hdecomp, hmix H₀, hH₀_eq]
  gcongr
  exact hε.1.le

/-- **Huber's minimax property (upper half of the saddle point).** Under the calibration equation
`2 φ(k) / k - 2 Φ(-k) = ε / (1 - ε)` with `k > 0`, for every contaminating probability measure
`H` (in particular every symmetric contamination `H`), the Huber asymptotic variance functional
`V(ψₖ, G) = ∫ ψₖ² dG / G((-k, k))²` at `G = (1 - ε) Φ + ε H` is at most its value at Huber's
least favourable distribution `G₀`, which equals `(∫ ψₖ² dG₀)⁻¹`. -/
theorem huber_minimax {ε k : ℝ} (hk : 0 < k)
    (hkeq : 2 * gaussianPDFReal 0 1 k / k - 2 * cdf (gaussianReal 0 1) (-k) = ε / (1 - ε))
    (H : Measure ℝ) [IsProbabilityMeasure H] :
    let G := ENNReal.ofReal (1 - ε) • gaussianReal 0 1 + ENNReal.ofReal ε • H
    (∫ x, huberScore k x ^ 2 ∂G) / (G.real (Ioo (-k) k)) ^ 2 ≤
      (∫ x, huberScore k x ^ 2 ∂huberLeastFavorableMeasure ε k) /
        ((huberLeastFavorableMeasure ε k).real (Ioo (-k) k)) ^ 2 := by
  intro G
  have hε := mem_Ioo_of_huber_cutoff_eq hk hkeq
  have hden_pos := measureReal_Ioo_huberLeastFavorableMeasure_pos hε.2 hk
  have hden_le : (huberLeastFavorableMeasure ε k).real (Ioo (-k) k) ≤ G.real (Ioo (-k) k) := by
    rw [measureReal_Ioo_huberLeastFavorableMeasure hε.2.le k, measureReal_def, measureReal_def]
    simp only [G, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.2 hε.2).le,
      ENNReal.toReal_ofReal hε.1.le]
    linarith [mul_nonneg hε.1.le (ENNReal.toReal_nonneg (a := H (Ioo (-k) k)))]
  exact div_le_div₀ (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_sq_huberScore_le_leastFavorable hk hkeq H) (pow_pos hden_pos 2)
    (pow_le_pow_left₀ hden_pos.le hden_le 2)

private theorem not_isFiniteMeasure_huberLeastFavorableMeasure_of_neg {ε k : ℝ} (hε : ε < 1)
    (hk : k < 0) : ¬ IsFiniteMeasure (huberLeastFavorableMeasure ε k) := by
  rw [not_isFiniteMeasure_iff, huberLeastFavorableMeasure_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlb : ∀ x : ℝ, (1 - ε) * gaussianPDFReal 0 1 k ≤ huberLeastFavorableDensity ε k x := by
    intro x
    rw [huberLeastFavorableDensity_of_lt_abs (hk.trans_le (abs_nonneg x))]
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (gaussianPDFReal_nonneg 0 1 k) ?_)
      (sub_pos.2 hε).le
    exact Real.one_le_exp (by nlinarith [abs_nonneg x])
  have hc : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 - ε) * gaussianPDFReal 0 1 k) :=
    ENNReal.ofReal_pos.2 (mul_pos (sub_pos.2 hε) (gaussianPDFReal_pos 0 1 k one_ne_zero))
  exact eq_top_mono (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hlb x))
    (by rw [lintegral_const]; simp [hc.ne'])

/-- **Huber's minimax property (lower half of the saddle point).** At Huber's least favourable
distribution `G₀`, every locally absolutely continuous score `ψ` with `ψ²` integrable under `G₀`
and `∫ ψ' dG₀ ≠ 0` has asymptotic variance `∫ ψ² dG₀ / (∫ ψ' dG₀)²` at least
`1 / I(G₀) = (∫ ψₖ² dG₀)⁻¹`. -/
theorem huber_minimax_le_of_absolutelyContinuous (ε k : ℝ) {ψ : ℝ → ℝ}
    (hψac : ∀ a b, AbsolutelyContinuousOnInterval ψ a b)
    (hψ2 : Integrable (fun x ↦ ψ x ^ 2) (huberLeastFavorableMeasure ε k))
    (hψ0 : ∫ x, deriv ψ x ∂huberLeastFavorableMeasure ε k ≠ 0) :
    (∫ x, huberScore k x ^ 2 ∂huberLeastFavorableMeasure ε k)⁻¹ ≤
      (∫ x, ψ x ^ 2 ∂huberLeastFavorableMeasure ε k) /
        (∫ x, deriv ψ x ∂huberLeastFavorableMeasure ε k) ^ 2 := by
  rcases le_or_gt 1 ε with hε | hε
  · simp [huberLeastFavorableMeasure_of_one_le hε] at hψ0
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · have hnotint : ¬ Integrable (fun x ↦ huberScore k x ^ 2) (huberLeastFavorableMeasure ε k) := by
      have heq : (fun x ↦ huberScore k x ^ 2) = fun _ ↦ k ^ 2 := funext fun x ↦ by
        rw [huberScore_def, max_eq_left ((min_le_left k x).trans (by linarith)), neg_sq]
      rw [heq, integrable_const_iff]
      push Not
      exact ⟨pow_ne_zero 2 hkneg.ne,
        not_isFiniteMeasure_huberLeastFavorableMeasure_of_neg hε hkneg⟩
    rw [integral_undef hnotint, inv_zero]
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  · have hzero : ∀ x, huberScore 0 x ^ 2 = 0 := fun x ↦ by simp [huberScore_def]
    simp only [hzero, integral_zero, inv_zero]
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  · have : IsFiniteMeasure (huberLeastFavorableMeasure ε k) :=
      isFiniteMeasure_huberLeastFavorableMeasure ε hkpos
    have hψcont : Continuous ψ := continuous_iff_continuousAt.2 fun x ↦
      (hψac (x - 1) (x + 1)).continuousOn.continuousAt
        (by rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith))
    have hψL2 : MemLp ψ 2 (huberLeastFavorableMeasure ε k) :=
      (memLp_two_iff_integrable_sq hψcont.aestronglyMeasurable).2 hψ2
    have hψkL2 : MemLp (huberScore k) 2 (huberLeastFavorableMeasure ε k) :=
      MemLp.of_bound (continuous_huberScore k).aestronglyMeasurable k
        (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_huberScore_le hkpos.le x)
    have hibp := integral_deriv_huberLeastFavorableMeasure ε hkpos.le hψac
      (hψL2.integrable one_le_two) (Integrable.of_integral_ne_zero hψ0)
    have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hψL2 hψkL2
    rw [← hibp] at hcs
    have hIpos : 0 < ∫ x, huberScore k x ^ 2 ∂huberLeastFavorableMeasure ε k := by
      rw [integral_sq_huberScore_huberLeastFavorableMeasure ε hkpos.le]
      exact measureReal_Ioo_huberLeastFavorableMeasure_pos hε hkpos
    rw [inv_eq_one_div, div_le_div_iff₀ hIpos (sq_pos_of_ne_zero hψ0), one_mul]
    linarith

end TauCeti
