/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.Statistics.Learning.Privacy.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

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
* `TauCeti.randomizedResponse_spec`: the conjunction of these statements for `ε > 0`.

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

/-- The randomized-response rate vanishes at `ε = 0`. -/
@[simp]
theorem rrRate_zero : rrRate 0 = 0 := by simp [rrRate_def]

/-- The randomized-response rate lies strictly between `-1` and `1`. -/
theorem abs_rrRate_lt_one (ε : ℝ) : |rrRate ε| < 1 := by
  have h := Real.exp_pos ε
  rw [rrRate_def, abs_div, abs_of_pos (by linarith : 0 < Real.exp ε + 1),
    div_lt_one (by linarith), abs_lt]
  constructor <;> linarith

/-- The randomized-response rate is positive for positive `ε`. -/
theorem rrRate_pos {ε : ℝ} (hε : 0 < ε) : 0 < rrRate ε := by
  rw [rrRate_def]
  have := Real.one_lt_exp_iff.2 hε
  exact div_pos (by linarith) (by linarith)

/-- The randomized-response rate is nonnegative for nonnegative `ε`. -/
theorem rrRate_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ rrRate ε := by
  rw [rrRate_def]
  have := Real.one_le_exp_iff.2 hε
  exact div_nonneg (by linarith) (by linarith)

/-- The randomized-response rate vanishes only at `ε = 0`. -/
theorem rrRate_ne_zero {ε : ℝ} (hε : ε ≠ 0) : rrRate ε ≠ 0 := by
  rw [rrRate_def]
  have := Real.exp_pos ε
  refine div_ne_zero (sub_ne_zero.2 ?_) (by linarith)
  rwa [Ne, Real.exp_eq_one_iff]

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

/-- For an input `x ∈ [-1, 1]`, `|ρ_ε x| ≤ 1`. -/
theorem abs_rrRate_mul_le_one (ε : ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |rrRate ε * x| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg (rrRate ε), abs_nonneg x, abs_rrRate_lt_one ε, abs_le.2 hx]

/-- Randomized response at an input `x` with `|ρ_ε x| ≤ 1`, in particular at `x ∈ [-1, 1]`, is a
probability measure. -/
theorem isProbabilityMeasure_randomizedResponse {ε x : ℝ} (hx : |rrRate ε * x| ≤ 1) :
    IsProbabilityMeasure (randomizedResponse ε x) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  constructor
  rw [randomizedResponse_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf
  exact ENNReal.ofReal_one

/-- The integral of a function `g` against randomized response at an input `x` with
`|ρ_ε x| ≤ 1` is `((1 + ρ_ε x) / 2) g 1 + ((1 - ρ_ε x) / 2) g (-1)`. -/
theorem integral_randomizedResponse {ε x : ℝ} (hx : |rrRate ε * x| ≤ 1) (g : ℝ → ℝ) :
    ∫ z, g z ∂(randomizedResponse ε x) =
      (1 + rrRate ε * x) / 2 * g 1 + (1 - rrRate ε * x) / 2 * g (-1) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [randomizedResponse_def, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
  · exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Randomized response at an input `x` with `|ρ_ε x| ≤ 1` has mean `ρ_ε x`. -/
theorem integral_id_randomizedResponse {ε x : ℝ} (hx : |rrRate ε * x| ≤ 1) :
    ∫ z, z ∂(randomizedResponse ε x) = rrRate ε * x :=
  (integral_randomizedResponse hx fun z ↦ z).trans (by ring)

/-- Randomized response is almost surely `±1`, in particular in `[-1, 1]`. -/
theorem ae_mem_Icc_randomizedResponse (ε x : ℝ) :
    ∀ᵐ z ∂(randomizedResponse ε x), z ∈ Icc (-1 : ℝ) 1 := by
  rw [randomizedResponse_def, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _,
    Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _⟩

/-- Randomized response is a finite measure at every input. -/
theorem isFiniteMeasure_randomizedResponse (ε x : ℝ) :
    IsFiniteMeasure (randomizedResponse ε x) :=
  ⟨by simp [randomizedResponse_def]⟩

/-- The release of randomized response has finite moments of every order. -/
theorem memLp_id_randomizedResponse (ε x : ℝ) (p : ℝ≥0∞) :
    MemLp (fun z : ℝ ↦ z) p (randomizedResponse ε x) :=
  have := isFiniteMeasure_randomizedResponse ε x
  MemLp.of_bound measurable_id'.aestronglyMeasurable 1
    ((ae_mem_Icc_randomizedResponse ε x).mono fun _ hz ↦ abs_le.2 hz)

/-- **Randomized response is locally private**: for `ε ≥ 0` it is `ε`-locally private on
`[-1, 1]`. -/
theorem isLocallyPrivate_randomizedResponse {ε : ℝ} (hε : 0 ≤ ε) :
    IsLocallyPrivate (fun x : Icc (-1 : ℝ) 1 ↦ randomizedResponse ε x) ε := by
  refine isLocallyPrivate_iff.2 fun x x' B hB ↦ ?_
  simp only [← integral_indicator_one hB,
    integral_randomizedResponse (abs_rrRate_mul_le_one ε x.property),
    integral_randomizedResponse (abs_rrRate_mul_le_one ε x'.property)]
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
theorem measurable_randomizedResponse (ε : ℝ) : Measurable (randomizedResponse ε) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  simp only [randomizedResponse_def, add_apply, smul_apply, smul_eq_mul]
  fun_prop

/-- **The release law of randomized response**: for a probability measure `P` on `[-1, 1]` with
mean `m`, the law of the release of an input drawn from `P` is `randomizedResponse ε m`. -/
theorem bind_randomizedResponse (ε : ℝ) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1) :
    P.bind (randomizedResponse ε) = randomizedResponse ε (∫ x, x ∂P) := by
  have hi := Integrable.of_mem_Icc (-1) 1 aemeasurable_id' hP
  -- `∫⁻ ofReal ((1 + r x) / 2) dP = ofReal ((1 + r m) / 2)` for `|r| < 1`.
  have key (r : ℝ) (hr : |r| < 1) :
      ∫⁻ x, ENNReal.ofReal ((1 + r * x) / 2) ∂P = ENNReal.ofReal ((1 + r * ∫ x, x ∂P) / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ (1 + r * x) / 2)
      (((integrable_const 1).add (hi.const_mul r)).div_const 2) (hP.mono fun x hx ↦ ?_),
      integral_div, integral_add (integrable_const 1) (hi.const_mul r), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    simp only [Pi.zero_apply]
    nlinarith [abs_lt.1 hr, hx.1, hx.2]
  ext s hs
  rw [Measure.bind_apply hs (measurable_randomizedResponse ε).aemeasurable]
  simp only [randomizedResponse_def, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
    lintegral_mul_const _ (by fun_prop), key _ (abs_rrRate_lt_one ε)]
  simp only [sub_eq_add_neg, ← neg_mul]
  rw [key _ (by rw [abs_neg]; exact abs_rrRate_lt_one ε)]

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

/-- **Unbiasedness**: for `ε ≠ 0`, a nonempty finite set `ι` of individuals with independent
inputs of law `P` on `[-1, 1]` and their releases `Z_i`, the rescaled mean
`∑ Z_i / (|ι| ρ_ε)` is unbiased for the mean of `P`. -/
theorem integral_sum_div_rrRate [Nonempty ι] [IsProbabilityMeasure P] (hε : ε ≠ 0)
    (hP : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1) :
    ∫ z, (∑ i, z i) / (Fintype.card ι * rrRate ε)
        ∂(Measure.pi fun _ : ι ↦ P.bind (randomizedResponse ε)) = ∫ x, x ∂P := by
  have hm := abs_rrRate_mul_le_one ε <|
    (convex_Icc _ _).integral_mem isClosed_Icc hP (Integrable.of_mem_Icc (-1) 1 aemeasurable_id' hP)
  have := isProbabilityMeasure_randomizedResponse hm
  have hQ := (memLp_id_randomizedResponse ε (∫ x, x ∂P) 1).integrable le_rfl
  have hE (i : ι) : ∫ z, z i ∂(Measure.pi fun _ : ι ↦ randomizedResponse ε (∫ x, x ∂P)) =
      rrRate ε * ∫ x, x ∂P :=
    (integral_comp_eval (X := fun _ : ι ↦ ℝ) (μ := fun _ ↦ randomizedResponse ε (∫ x, x ∂P))
      (i := i) (f := fun z : ℝ ↦ z) hQ.aestronglyMeasurable).trans
      (integral_id_randomizedResponse hm)
  rw [bind_randomizedResponse ε hP, integral_div,
    integral_finsetSum _ fun i _ ↦ integrable_comp_eval (i := i) hQ]
  simp only [hE, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := rrRate_ne_zero hε
  field_simp

/-- **Mean squared error**: for `ε ≠ 0`, a nonempty finite set `ι` of individuals with independent
inputs of law `P` on `[-1, 1]` and their releases `Z_i`, the rescaled mean `∑ Z_i / (|ι| ρ_ε)` has
mean squared error at most `1 / (|ι| ρ_ε²)`. -/
theorem integral_sq_sum_div_rrRate_sub_le [Nonempty ι] [IsProbabilityMeasure P] (hε : ε ≠ 0)
    (hP : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1) :
    ∫ z, ((∑ i, z i) / (Fintype.card ι * rrRate ε) - ∫ x, x ∂P) ^ 2
        ∂(Measure.pi fun _ : ι ↦ P.bind (randomizedResponse ε)) ≤
      1 / (Fintype.card ι * rrRate ε ^ 2) := by
  have hunb := integral_sum_div_rrRate (ι := ι) hε hP
  have hm := abs_rrRate_mul_le_one ε <|
    (convex_Icc _ _).integral_mem isClosed_Icc hP (Integrable.of_mem_Icc (-1) 1 aemeasurable_id' hP)
  rw [bind_randomizedResponse ε hP] at hunb ⊢
  set Q := randomizedResponse ε (∫ x, x ∂P)
  have := isProbabilityMeasure_randomizedResponse hm
  set c := (Fintype.card ι : ℝ) * rrRate ε
  -- The mean squared error of the unbiased estimate is its variance.
  have hvar := variance_eq_integral (μ := Measure.pi fun _ : ι ↦ Q)
    (X := fun z ↦ (∑ i, z i) / c) (by fun_prop)
  rw [hunb] at hvar
  rw [← hvar]
  -- The variance of the sum is the sum of the variances, each at most `1`.
  have hsum := variance_sum_pi (μ := fun _ : ι ↦ Q) (X := fun _ z ↦ z) fun _ ↦
    memLp_id_randomizedResponse ε (∫ x, x ∂P) 2
  rw [Finset.sum_fn] at hsum
  have hV : Var[fun z : ℝ ↦ z; Q] ≤ 1 := by
    have := variance_le_sub_mul_sub (ae_mem_Icc_randomizedResponse ε (∫ x, x ∂P))
      measurable_id'.aemeasurable
    nlinarith [sq_nonneg (∫ z, z ∂Q)]
  simp only [div_eq_mul_inv _ c, variance_mul_const, hsum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have := rrRate_ne_zero hε
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc (Fintype.card ι : ℝ) * Var[fun z : ℝ ↦ z; Q] * c⁻¹ ^ 2 ≤ Fintype.card ι * 1 * c⁻¹ ^ 2 := by
        gcongr
    _ = 1 / (Fintype.card ι * rrRate ε ^ 2) := by
        simp only [c]
        field_simp

/-- **Mean squared error after clipping**: for `ε ≠ 0`, a nonempty finite set `ι` of individuals
with independent inputs of law `P` on `[-1, 1]` and their releases `Z_i`, the clipping to
`[-1, 1]` of the rescaled mean `∑ Z_i / (|ι| ρ_ε)` has mean squared error at most
`min 4 (1 / (|ι| ρ_ε²))`. -/
theorem integral_sq_clipUnit_sub_le [Nonempty ι] [IsProbabilityMeasure P] (hε : ε ≠ 0)
    (hP : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1) :
    ∫ z, (clipUnit ((∑ i, z i) / (Fintype.card ι * rrRate ε)) - ∫ x, x ∂P) ^ 2
        ∂(Measure.pi fun _ : ι ↦ P.bind (randomizedResponse ε)) ≤
      min 4 (1 / (Fintype.card ι * rrRate ε ^ 2)) := by
  have hmse := integral_sq_sum_div_rrRate_sub_le (ι := ι) hε hP
  have hmem : ∫ x, x ∂P ∈ Icc (-1 : ℝ) 1 :=
    (convex_Icc _ _).integral_mem isClosed_Icc hP (Integrable.of_mem_Icc (-1) 1 aemeasurable_id' hP)
  have := isProbabilityMeasure_randomizedResponse (abs_rrRate_mul_le_one ε hmem)
  rw [bind_randomizedResponse ε hP] at hmse ⊢
  set m := ∫ x, x ∂P
  set c := (Fintype.card ι : ℝ) * rrRate ε
  -- Pointwise, the clipped error is at most `2` and at most the unclipped error.
  have h4 (t : ℝ) : (clipUnit t - m) ^ 2 ≤ 4 := by
    have := clipUnit_mem_Icc t
    nlinarith [this.1, this.2, hmem.1, hmem.2]
  have hle (t : ℝ) : (clipUnit t - m) ^ 2 ≤ (t - m) ^ 2 :=
    sq_le_sq.2 (by simpa only [clipUnit_of_mem hmem] using abs_clipUnit_sub_clipUnit_le t m)
  have hint : Integrable (fun z : ι → ℝ ↦ (clipUnit ((∑ i, z i) / c) - m) ^ 2)
      (Measure.pi fun _ : ι ↦ randomizedResponse ε m) :=
    Integrable.of_bound (by fun_prop) 4 (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h4 _)
  have hcoord (i : ι) : MemLp (fun z : ι → ℝ ↦ z i) 2
      (Measure.pi fun _ : ι ↦ randomizedResponse ε m) :=
    (memLp_id_randomizedResponse ε m 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ randomizedResponse ε m) i)
  have hT := (MemLp.mul_const (memLp_finsetSum Finset.univ (f := fun i (z : ι → ℝ) ↦ z i)
    fun i _ ↦ hcoord i) c⁻¹).sub (memLp_const m)
  simp only [← div_eq_mul_inv] at hT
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
