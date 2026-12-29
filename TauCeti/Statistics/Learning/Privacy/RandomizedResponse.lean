/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.Learning.Privacy.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Function.LpSeminorm.Clipping
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Randomized response on `[-1, 1]`

For a privacy parameter `ε`, the **randomized-response rate** is
`ρ_ε = (e^ε - 1) / (e^ε + 1)` (`TauCeti.rrRate`), and **randomized response**
(`TauCeti.randomizedResponse ε x`) releases, for an input `x ∈ [-1, 1]`, the value `1` with
probability `(1 + ρ_ε x) / 2` and `-1` otherwise. The release has mean `ρ_ε x`, so for `ε ≠ 0`,
`n ≥ 1` individuals with independent inputs of law `P` on `[-1, 1]`, releasing `Z_1, …, Z_n`, give
the unbiased estimate `∑ Z_i / (n ρ_ε)` of the mean of `P`. Clipping to `[-1, 1]`
(`TauCeti.clipUnit`) bounds its error by `2`.

## Main results

* `TauCeti.rrRate_eq_tanh_half` identifies the rate `ρ_ε` with `tanh(ε / 2)`.
* `TauCeti.isLocallyPrivate_randomizedResponse`: for `ε ≥ 0`, randomized response is `ε`-locally
  private on `[-1, 1]`.
* `TauCeti.integral_id_randomizedResponse`: for `x ∈ [-1, 1]` the release has mean `ρ_ε x`.
* `TauCeti.bind_randomizedResponse`: for a probability measure `P` on `[-1, 1]` with mean `m`,
  the law of the release of an input drawn from `P` is `randomizedResponse ε m`.
* `TauCeti.integral_sum_div_rrRate`: for `ε ≠ 0` and a nonempty finite set of `n` individuals,
  the rescaled mean `∑ Z_i / (n ρ_ε)` of their independent releases is unbiased for the mean of
  `P`.
* `TauCeti.integral_sq_sum_div_rrRate_sub_le`: its mean squared error is at most `1 / (n ρ_ε²)`.
* `TauCeti.integral_sq_clipUnit_sub_le`: the mean squared error of its clipping to `[-1, 1]` is at
  most `min 4 (1 / (n ρ_ε²))`.
* `TauCeti.randomizedResponse_spec`: local privacy, the conditional mean, unbiasedness and both
  mean squared error bounds for `ε > 0`.

The definitions `TauCeti.rrRate`, `TauCeti.randomizedResponse` and `TauCeti.clipUnit` come with
their basic API: `TauCeti.rrRate_zero`, `TauCeti.abs_rrRate_lt_one`, `TauCeti.rrRate_pos`,
`TauCeti.rrRate_nonneg`, `TauCeti.rrRate_ne_zero`, `TauCeti.one_add_rrRate`,
`TauCeti.abs_rrRate_mul_le_one`, `TauCeti.isProbabilityMeasure_randomizedResponse`,
`TauCeti.integral_randomizedResponse`, `TauCeti.ae_mem_Icc_randomizedResponse`,
`TauCeti.isFiniteMeasure_randomizedResponse`, `TauCeti.memLp_id_randomizedResponse`,
`TauCeti.measurable_randomizedResponse`, `TauCeti.clipUnit_eq_projIcc`,
`TauCeti.clipUnit_mem_Icc`, `TauCeti.clipUnit_of_mem`, `TauCeti.continuous_clipUnit` and
`TauCeti.abs_clipUnit_sub_clipUnit_le`.

## References

* C. Dwork and A. Roth, *The algorithmic foundations of differential privacy*, Foundations and
  Trends in Theoretical Computer Science 9, 2014, Claim 3.5, p. 30.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-! ### The randomized-response rate -/

/-- The **randomized-response rate** `ρ_ε = (e^ε - 1) / (e^ε + 1)`. -/
def rrRate (ε : ℝ) : ℝ := (Real.exp ε - 1) / (Real.exp ε + 1)

/-- The defining formula of `rrRate`. -/
theorem rrRate_def (ε : ℝ) : rrRate ε = (Real.exp ε - 1) / (Real.exp ε + 1) := (rfl)

/-- The randomized-response rate is the hyperbolic tangent of half the privacy parameter. -/
theorem rrRate_eq_tanh_half (ε : ℝ) : rrRate ε = Real.tanh (ε / 2) := by
  rw [rrRate_def, Real.tanh_half]

/-- The randomized-response rate vanishes at `ε = 0`. -/
@[simp]
theorem rrRate_zero : rrRate 0 = 0 := by simp [rrRate_def]

/-- The randomized-response rate lies strictly between `-1` and `1`. -/
theorem abs_rrRate_lt_one (ε : ℝ) : |rrRate ε| < 1 := by
  rw [rrRate_eq_tanh_half]
  exact Real.abs_tanh_lt_one _

/-- The randomized-response rate is positive for positive `ε`. -/
theorem rrRate_pos {ε : ℝ} (hε : 0 < ε) : 0 < rrRate ε := by
  rw [rrRate_eq_tanh_half, Real.tanh_pos_iff]
  positivity

/-- The randomized-response rate is nonnegative for nonnegative `ε`. -/
theorem rrRate_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ rrRate ε := by
  rw [rrRate_eq_tanh_half, Real.tanh_nonneg_iff]
  positivity

/-- The randomized-response rate vanishes only at `ε = 0`. -/
theorem rrRate_ne_zero {ε : ℝ} (hε : ε ≠ 0) : rrRate ε ≠ 0 := by
  rw [rrRate_eq_tanh_half, ← Real.tanh_zero, Ne, Real.tanh_injective.eq_iff]
  exact div_ne_zero hε two_ne_zero

/-- `1 + ρ_ε = e^ε (1 - ρ_ε)`: the two release probabilities of randomized response at the inputs
`±1` have ratio `e^ε`. -/
theorem one_add_rrRate (ε : ℝ) : 1 + rrRate ε = Real.exp ε * (1 - rrRate ε) := by
  have := Real.exp_pos ε
  rw [rrRate_def]
  field_simp
  ring

/-! ### Randomized response -/

/-- **Randomized response** with parameter `ε` on an input `x ∈ [-1, 1]`: release `1` with
probability `(1 + ρ_ε x) / 2` and `-1` with probability `(1 - ρ_ε x) / 2`. For `|ρ_ε x| > 1`
the negative weight is truncated to `0`. -/
def randomizedResponse (ε x : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 + rrRate ε * x) / 2) • Measure.dirac 1 +
    ENNReal.ofReal ((1 - rrRate ε * x) / 2) • Measure.dirac (-1)

/-- The defining formula of `randomizedResponse`. -/
theorem randomizedResponse_def (ε x : ℝ) :
    randomizedResponse ε x = ENNReal.ofReal ((1 + rrRate ε * x) / 2) • Measure.dirac 1 +
      ENNReal.ofReal ((1 - rrRate ε * x) / 2) • Measure.dirac (-1) := (rfl)

/-- The mass assigned to `1`, including truncation for out-of-range inputs. -/
@[simp, grind =]
theorem randomizedResponse_apply_singleton_one (ε x : ℝ) :
    randomizedResponse ε x {1} = ENNReal.ofReal ((1 + rrRate ε * x) / 2) := by
  norm_num [randomizedResponse_def, Measure.dirac_apply]

/-- The mass assigned to `-1`, including truncation for out-of-range inputs. -/
@[simp, grind =]
theorem randomizedResponse_apply_singleton_neg_one (ε x : ℝ) :
    randomizedResponse ε x {-1} = ENNReal.ofReal ((1 - rrRate ε * x) / 2) := by
  norm_num [randomizedResponse_def, Measure.dirac_apply]

/-- For an input `x ∈ [-1, 1]`, `|ρ_ε x| ≤ 1`. -/
theorem abs_rrRate_mul_le_one (ε : ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |rrRate ε * x| ≤ 1 := by
  exact abs_mul_le_of_abs_le_one (abs_rrRate_lt_one ε).le (abs_le.2 hx)

/-- For valid weights, randomized response is the Bernoulli law on `1` and `-1` with
success probability `(1 + ρ_ε x) / 2`. -/
theorem randomizedResponse_eq_bernoulliMeasure {ε x : ℝ} (hx : |rrRate ε * x| ≤ 1) :
    randomizedResponse ε x = bernoulliMeasure 1 (-1)
      ⟨(1 + rrRate ε * x) / 2, by
        obtain ⟨hl, hu⟩ := abs_le.mp hx
        constructor <;> linarith⟩ := by
  have hp : 1 - (1 + rrRate ε * x) / 2 = (1 - rrRate ε * x) / 2 := by ring
  simp only [randomizedResponse_def, bernoulliMeasure_def, ← Measure.coe_nnreal_smul,
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hp]

/-- Randomized response at an input `x` with `|ρ_ε x| ≤ 1`, in particular at `x ∈ [-1, 1]`, is a
probability measure. -/
theorem isProbabilityMeasure_randomizedResponse {ε x : ℝ} (hx : |rrRate ε * x| ≤ 1) :
    IsProbabilityMeasure (randomizedResponse ε x) := by
  rw [randomizedResponse_eq_bernoulliMeasure hx]
  infer_instance

/-- The integral of a function `g` against randomized response at an input `x` with
`|ρ_ε x| ≤ 1` is `((1 + ρ_ε x) / 2) g 1 + ((1 - ρ_ε x) / 2) g (-1)`. -/
theorem integral_randomizedResponse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ε x : ℝ} (hx : |rrRate ε * x| ≤ 1) (g : ℝ → E) :
    ∫ z, g z ∂(randomizedResponse ε x) =
      ((1 + rrRate ε * x) / 2) • g 1 + ((1 - rrRate ε * x) / 2) • g (-1) := by
  rw [randomizedResponse_eq_bernoulliMeasure hx, integral_bernoulliMeasure]
  congr 2
  ring

/-- Randomized response at an input `x` with `|ρ_ε x| ≤ 1` has mean `ρ_ε x`. -/
theorem integral_id_randomizedResponse {ε x : ℝ} (hx : |rrRate ε * x| ≤ 1) :
    ∫ z, z ∂(randomizedResponse ε x) = rrRate ε * x :=
  (integral_randomizedResponse hx fun z ↦ z).trans (by simp only [smul_eq_mul]; ring)

/-- Randomized response lies almost surely in `[-1, 1]`. -/
theorem ae_mem_Icc_randomizedResponse (ε x : ℝ) :
    ∀ᵐ z ∂(randomizedResponse ε x), z ∈ Icc (-1 : ℝ) 1 := by
  rw [randomizedResponse_def, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _,
    Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _⟩

/-- Randomized response is a finite measure at every input. -/
instance isFiniteMeasure_randomizedResponse (ε x : ℝ) :
    IsFiniteMeasure (randomizedResponse ε x) :=
  ⟨by simp [randomizedResponse_def]⟩

/-- The release of randomized response has finite moments of every order. -/
theorem memLp_id_randomizedResponse (ε x : ℝ) (p : ℝ≥0∞) :
    MemLp (fun z : ℝ ↦ z) p (randomizedResponse ε x) :=
  MemLp.of_bound measurable_id'.aestronglyMeasurable 1
    ((ae_mem_Icc_randomizedResponse ε x).mono fun _ hz ↦ abs_le.2 hz)

/-- **Randomized response is locally private**: for `ε ≥ 0` it is `ε`-locally private on
`[-1, 1]`. -/
theorem isLocallyPrivate_randomizedResponse {ε : ℝ} (hε : 0 ≤ ε) :
    IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ randomizedResponse ε x) ε := by
  refine isLocallyPrivate_iff.2 fun x x' B hB ↦ ?_
  simp only [← integral_indicator_one hB,
    integral_randomizedResponse (abs_rrRate_mul_le_one ε x.property),
    integral_randomizedResponse (abs_rrRate_mul_le_one ε x'.property), smul_eq_mul]
  -- Each release probability changes by a factor at most `(1 + ρ_ε) / (1 - ρ_ε) = e^ε`.
  have hρ := rrRate_nonneg hε
  have he := Real.exp_pos ε
  have h1 := one_add_rrRate ε
  obtain ⟨hx1, hx2⟩ := x.property
  obtain ⟨hy1, hy2⟩ := x'.property
  have hp : (1 + rrRate ε * x) / 2 ≤ Real.exp ε * ((1 + rrRate ε * x') / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hx2 hρ, mul_le_mul_of_nonneg_left hy1 hρ]
  have hq : (1 - rrRate ε * x) / 2 ≤ Real.exp ε * ((1 - rrRate ε * x') / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 hρ, mul_le_mul_of_nonneg_left hy2 hρ]
  have hi (z : ℝ) : 0 ≤ B.indicator (1 : ℝ → ℝ) z := indicator_nonneg (fun _ _ ↦ zero_le_one) z
  nlinarith [mul_le_mul_of_nonneg_right hp (hi 1), mul_le_mul_of_nonneg_right hq (hi (-1))]

/-- Randomized response is measurable as a map from inputs to measures. -/
@[fun_prop]
theorem measurable_randomizedResponse (ε : ℝ) : Measurable (randomizedResponse ε) := by
  unfold randomizedResponse
  fun_prop

/-- **The release law of randomized response**: for a probability measure `P` on `[-1, 1]` with
mean `m`, the law of the release of an input drawn from `P` is `randomizedResponse ε m`. -/
theorem bind_randomizedResponse (ε : ℝ) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1) :
    P.bind (randomizedResponse ε) = randomizedResponse ε (∫ x, x ∂P) := by
  have hi := Integrable.of_mem_Icc (-1) 1 aemeasurable_id' hP
  -- `∫⁻ ofReal ((1 + r x) / 2) dP = ofReal ((1 + r m) / 2)` for `|r| < 1`.
  have key (r : ℝ) (hr : |r| < 1) (c : ℝ≥0∞) :
      ∫⁻ x, ENNReal.ofReal ((1 + r * x) / 2) * c ∂P =
        ENNReal.ofReal ((1 + r * ∫ x, x ∂P) / 2) * c := by
    rw [lintegral_mul_const _ (by fun_prop)]
    have hint : Integrable (fun x ↦ (1 + r * x) / 2) P :=
      ((integrable_const (1 : ℝ)).add (hi.const_mul r)).div_const 2
    have hnn : 0 ≤ᵐ[P] fun x ↦ (1 + r * x) / 2 := by
      filter_upwards [hP] with x hx
      simp only [Pi.zero_apply]
      linarith [(abs_le.mp (abs_mul_le_of_abs_le_one hr.le (abs_le.2 hx))).1]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [integral_div, integral_add (integrable_const 1) (hi.const_mul r), integral_const_mul]
    simp
  ext s hs
  rw [Measure.bind_apply hs (measurable_randomizedResponse ε).aemeasurable]
  simp only [randomizedResponse_def, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left (by fun_prop)]
  have hneg : |-(rrRate ε)| < 1 := by simpa using abs_rrRate_lt_one ε
  simp only [sub_eq_add_neg, ← neg_mul,
    key _ (abs_rrRate_lt_one ε), key _ hneg]

/-! ### Clipping to `[-1, 1]` -/

/-- **Clipping** to `[-1, 1]`: `clipUnit t = max (-1) (min 1 t)`. -/
def clipUnit (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- The defining formula of `clipUnit`. -/
theorem clipUnit_def (t : ℝ) : clipUnit t = max (-1) (min 1 t) := (rfl)

/-- Clipping is the projection `Set.projIcc` to `[-1, 1]`, followed by the inclusion. -/
theorem clipUnit_eq_projIcc (t : ℝ) : clipUnit t = projIcc (-1 : ℝ) 1 (by norm_num) t := by
  rw [clipUnit_def, coe_projIcc]

/-- Clipping takes values in `[-1, 1]`. -/
theorem clipUnit_mem_Icc (t : ℝ) : clipUnit t ∈ Icc (-1 : ℝ) 1 := by
  rw [clipUnit_eq_projIcc]
  exact Subtype.coe_prop _

/-- Clipping fixes the points of `[-1, 1]`. -/
@[simp]
theorem clipUnit_of_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : clipUnit t = t := by
  rw [clipUnit_eq_projIcc, projIcc_of_mem _ ht]

/-- Clipping is continuous. -/
@[fun_prop]
theorem continuous_clipUnit : Continuous clipUnit := by
  simp only [funext clipUnit_eq_projIcc]
  fun_prop

/-- Clipping is `1`-Lipschitz: `|clipUnit s - clipUnit t| ≤ |s - t|`. -/
theorem abs_clipUnit_sub_clipUnit_le (s t : ℝ) : |clipUnit s - clipUnit t| ≤ |s - t| := by
  simpa only [clipUnit_eq_projIcc] using abs_projIcc_sub_projIcc (by norm_num : (-1 : ℝ) ≤ 1)

/-! ### Estimating the mean from independent releases -/

section Estimation

variable {ι : Type*} [Fintype ι] {ε : ℝ} {P : Measure ℝ}

private theorem rrRate_integral_bounds (ε : ℝ) [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1) :
    (∫ x, x ∂P) ∈ Icc (-1 : ℝ) 1 ∧ |rrRate ε * ∫ x, x ∂P| ≤ 1 := by
  have hm := (convex_Icc _ _).integral_mem isClosed_Icc hP
    (Integrable.of_mem_Icc (-1) 1 aemeasurable_id' hP)
  exact ⟨hm, abs_rrRate_mul_le_one ε hm⟩

private theorem sum_div_rrRate_eq (z : ι → ℝ) (ε : ℝ) :
    (∑ i, z i) / (Fintype.card ι * rrRate ε) = finiteMean ℝ z / rrRate ε := by
  rw [finiteMean_eq_inv_smul_sum, smul_eq_mul, inv_mul_eq_div, div_mul_eq_div_div]

/-- **Unbiasedness**: for `ε ≠ 0`, a nonempty finite set `ι` of individuals with independent
inputs of law `P` on `[-1, 1]` and independent releases `Z_i`, the rescaled mean
`∑ Z_i / (|ι| ρ_ε)` is unbiased for the mean of `P`. -/
theorem integral_sum_div_rrRate [Nonempty ι] [IsProbabilityMeasure P] (hε : ε ≠ 0)
    (hP : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1) :
    ∫ z, (∑ i, z i) / (Fintype.card ι * rrRate ε)
        ∂(Measure.pi fun _ : ι ↦ P.bind (randomizedResponse ε)) = ∫ x, x ∂P := by
  have hm := (rrRate_integral_bounds ε hP).2
  have := isProbabilityMeasure_randomizedResponse hm
  have hQ := (memLp_id_randomizedResponse ε (∫ x, x ∂P) 1).integrable le_rfl
  simp only [bind_randomizedResponse ε hP, sum_div_rrRate_eq, integral_div]
  rw [integral_finiteMean_pi (ι := ι) hQ, integral_id_randomizedResponse hm,
    mul_div_cancel_left₀ _ (rrRate_ne_zero hε)]

/-- **Mean squared error**: for `ε ≠ 0`, a nonempty finite set `ι` of individuals with independent
inputs of law `P` on `[-1, 1]` and independent releases `Z_i`, the rescaled mean
`∑ Z_i / (|ι| ρ_ε)` has mean squared error at most `1 / (|ι| ρ_ε²)`. -/
theorem integral_sq_sum_div_rrRate_sub_le [Nonempty ι] [IsProbabilityMeasure P] (hε : ε ≠ 0)
    (hP : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1) :
    ∫ z, ((∑ i, z i) / (Fintype.card ι * rrRate ε) - ∫ x, x ∂P) ^ 2
        ∂(Measure.pi fun _ : ι ↦ P.bind (randomizedResponse ε)) ≤
      1 / (Fintype.card ι * rrRate ε ^ 2) := by
  have hunb := integral_sum_div_rrRate (ι := ι) hε hP
  have := isProbabilityMeasure_randomizedResponse (rrRate_integral_bounds ε hP).2
  simp only [bind_randomizedResponse ε hP, sum_div_rrRate_eq] at hunb ⊢
  set Q := randomizedResponse ε (∫ x, x ∂P)
  have hvar := variance_eq_integral (μ := Measure.pi fun _ : ι ↦ Q)
    (X := fun z ↦ finiteMean ℝ z / rrRate ε) (by
      simp only [finiteMean_eq_inv_smul_sum]
      fun_prop)
  rw [hunb] at hvar
  have hV : Var[fun z : ℝ ↦ z; Q] ≤ 1 := by
    simpa using variance_le_sq_of_bounded (ae_mem_Icc_randomizedResponse ε (∫ x, x ∂P))
      measurable_id'.aemeasurable
  have hmean : Var[finiteMean ℝ; Measure.pi fun _ : ι ↦ Q] =
      (Fintype.card ι : ℝ)⁻¹ * Var[fun z : ℝ ↦ z; Q] :=
    variance_finiteMean_pi (ι := ι) (memLp_id_randomizedResponse ε (∫ x, x ∂P) 2)
  rw [← hvar]
  simp only [div_eq_mul_inv, variance_mul_const, hmean, mul_inv, inv_pow, one_mul]
  gcongr
  simpa using mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹)

/-- **Mean squared error after clipping**: for `ε ≠ 0`, a nonempty finite set `ι` of individuals
with independent inputs of law `P` on `[-1, 1]` and independent releases `Z_i`, the clipping to
`[-1, 1]` of the rescaled mean `∑ Z_i / (|ι| ρ_ε)` has mean squared error at most
`min 4 (1 / (|ι| ρ_ε²))`. -/
theorem integral_sq_clipUnit_sub_le [Nonempty ι] [IsProbabilityMeasure P] (hε : ε ≠ 0)
    (hP : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1) :
    ∫ z, (clipUnit ((∑ i, z i) / (Fintype.card ι * rrRate ε)) - ∫ x, x ∂P) ^ 2
        ∂(Measure.pi fun _ : ι ↦ P.bind (randomizedResponse ε)) ≤
      min 4 (1 / (Fintype.card ι * rrRate ε ^ 2)) := by
  have hmse := integral_sq_sum_div_rrRate_sub_le (ι := ι) hε hP
  obtain ⟨hmem, hm⟩ := rrRate_integral_bounds ε hP
  have := isProbabilityMeasure_randomizedResponse hm
  simp only [bind_randomizedResponse ε hP, sum_div_rrRate_eq] at hmse ⊢
  set m := ∫ x, x ∂P
  -- Pointwise, the clipped error is at most `2` and at most the unclipped error.
  have h4 (t : ℝ) : (clipUnit t - m) ^ 2 ≤ 4 := by
    have := clipUnit_mem_Icc t
    nlinarith [this.1, this.2, hmem.1, hmem.2]
  have hle (t : ℝ) : (clipUnit t - m) ^ 2 ≤ (t - m) ^ 2 :=
    sq_le_sq.2 (by simpa only [clipUnit_of_mem hmem] using abs_clipUnit_sub_clipUnit_le t m)
  have hmean := (memLp_id_randomizedResponse ε m 2).finiteMean_pi (ι := ι)
  have hscaled := hmean.mul_const (rrRate ε)⁻¹
  simp only [← div_eq_mul_inv] at hscaled
  have hint : Integrable (fun z : ι → ℝ ↦ (clipUnit (finiteMean ℝ z / rrRate ε) - m) ^ 2)
      (Measure.pi fun _ : ι ↦ randomizedResponse ε m) := by
    simpa only [clipUnit_def, Pi.sub_apply] using
      ((hscaled.max_min zero_le_one).sub (memLp_const m)).integrable_sq
  have hT := hscaled.sub (memLp_const m)
  refine le_min ?_ ((integral_mono hint hT.integrable_sq fun z ↦ hle _).trans hmse)
  simpa using integral_mono hint (integrable_const 4) fun z ↦ h4 _

end Estimation

/-- **Randomized response**: for `ε > 0`, randomized response is `ε`-locally private on
`[-1, 1]` with conditional mean `ρ_ε x`; for a probability measure `P` on `[-1, 1]` and `n ≥ 1`
independent releases, the rescaled mean `∑ Z_i / (n ρ_ε)` is unbiased for the mean of `P` with
mean squared error at most `1 / (n ρ_ε²)`, and its clipping to `[-1, 1]` has mean squared error
at most `min 4 (1 / (n ρ_ε²))`. -/
theorem randomizedResponse_spec (ε : ℝ) (hε : 0 < ε) :
    IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ randomizedResponse ε x) ε ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ∫ z, z ∂(randomizedResponse ε x) = rrRate ε * x) ∧
      ∀ (P : Measure ℝ), IsProbabilityMeasure P → P (Icc (-1 : ℝ) 1)ᶜ = 0 → ∀ n : ℕ, 0 < n →
        ∫ z, (∑ i, z i) / (n * rrRate ε)
            ∂(Measure.pi fun _ : Fin n ↦ P.bind (randomizedResponse ε)) = ∫ x, x ∂P ∧
        ∫ z, ((∑ i, z i) / (n * rrRate ε) - ∫ x, x ∂P) ^ 2
            ∂(Measure.pi fun _ : Fin n ↦ P.bind (randomizedResponse ε)) ≤
          1 / (n * rrRate ε ^ 2) ∧
        ∫ z, (clipUnit ((∑ i, z i) / (n * rrRate ε)) - ∫ x, x ∂P) ^ 2
            ∂(Measure.pi fun _ : Fin n ↦ P.bind (randomizedResponse ε)) ≤
          min 4 (1 / (n * rrRate ε ^ 2)) := by
  refine ⟨isLocallyPrivate_randomizedResponse hε.le,
    fun x hx ↦ integral_id_randomizedResponse (abs_rrRate_mul_le_one ε hx),
    fun P _ hP n hn ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hP' : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.2 hP
  have h1 := integral_sum_div_rrRate (ι := Fin n) hε.ne' hP'
  have h2 := integral_sq_sum_div_rrRate_sub_le (ι := Fin n) hε.ne' hP'
  have h3 := integral_sq_clipUnit_sub_le (ι := Fin n) hε.ne' hP'
  simp only [Fintype.card_fin] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end TauCeti
