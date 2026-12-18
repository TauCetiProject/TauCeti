/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Statistics.MissingData.MissingAtRandom
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Identification of the mean of a response missing at random

For a law `P` of observed data `(R, X, R Y)`, the identified mean `marMean P` is
`∫ E_{P[| R = 1]}[Y | X = x] dP(x)`: the regression of the response on the covariate among the
observed, through Mathlib's `ProbabilityTheory.condDistrib` under the conditioned law
`P[| R = 1]`, integrated over the law of the covariate. When the full-data law `Q` is missing at
random with a propensity bounded below by a positive constant and `Y` is integrable, the
identified mean of the observed law `Q.map observe` is the full-data mean `E Y`.

The proof weights by the inverse propensity. Under `Q[| R = 1]`, which is also the observed law
conditioned on `R = 1`, the regression `m(X)` is a version of `E[Y | X]`, so
`E[R Y / π₀(X)] = E[R m(X) / π₀(X)]`; by missingness at random the two sides are `E Y` and
`E m(X)`.

## Main definitions

* `TauCeti.marMean P`: the identified mean of a response missing at random.

## Main results

* `TauCeti.marMean_map_observe`: under missingness at random with propensity bounded below by a
  positive constant, `marMean (Q.map observe) = E Y`.

## References

* R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 3rd ed., Wiley, 2019.
* A. A. Tsiatis, *Semiparametric Theory and Missing Data*, Springer, 2006.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The identified mean of a missing-at-random response: the integral, over the law of `X`, of
the regression of `Y` on `X` among the observed, `∫ E_{P[| R = 1]}[Y | X = x] dP(x)`. -/
def marMean (P : Measure (Bool × X × ℝ)) : ℝ :=
  ∫ o, (∫ y, y ∂(condDistrib (fun o : Bool × X × ℝ ↦ o.2.2) (fun o ↦ o.2.1)
      (P[|{o | o.1 = true}]) o.2.1)) ∂P

/-- The defining formula of `TauCeti.marMean`. -/
theorem marMean_def (P : Measure (Bool × X × ℝ)) :
    marMean P = ∫ o, (∫ y, y ∂(condDistrib (fun o : Bool × X × ℝ ↦ o.2.2) (fun o ↦ o.2.1)
      (P[|{o | o.1 = true}]) o.2.1)) ∂P :=
  (rfl)

/-- The observed law conditioned on `R = 1` is the full-data law conditioned on `R = 1`: on that
event `observe` is the identity. -/
private theorem cond_map_observe (Q : Measure (Bool × X × ℝ)) :
    (Q.map observe)[|{o | o.1 = true}] = Q[|{w : Bool × X × ℝ | w.1 = true}] := by
  have hS : MeasurableSet {w : Bool × X × ℝ | w.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  have hpre : observe ⁻¹' {o : Bool × X × ℝ | o.1 = true} = {w | w.1 = true} := by
    ext w
    simp [observe_def]
  have hres : (Q.restrict {w | w.1 = true}).map observe = Q.restrict {w | w.1 = true} := by
    conv_rhs => rw [← Measure.map_id (μ := Q.restrict _)]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hS] with w (hw : w.1 = true)
    obtain ⟨r, x, y⟩ := w
    simp only at hw
    simp [hw, observe_def]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_apply measurable_observe hS, hpre,
    Measure.restrict_map measurable_observe hS, hpre, hres]

/-- An integral under `Q[| R = 1]` is `Q(R = 1)⁻¹ E[1{R = 1} F]`. -/
private theorem integral_cond_eq (Q : Measure (Bool × X × ℝ)) (F : Bool × X × ℝ → ℝ) :
    ∫ w, F w ∂Q[|{w : Bool × X × ℝ | w.1 = true}] =
      (Q.real {w | w.1 = true})⁻¹ * ∫ w, (if w.1 then F w else 0) ∂Q := by
  have hS : MeasurableSet {w : Bool × X × ℝ | w.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hS, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def]
  congr 2 with w
  simp [indicator_apply]

/-- A function integrable under `Q[| R = 1]`, with `Q(R = 1) ≠ 0`, gives an integrable
`1{R = 1} F` under `Q`. -/
private theorem integrable_ite_of_integrable_cond (Q : Measure (Bool × X × ℝ))
    [IsFiniteMeasure Q] (hQS : Q {w | w.1 = true} ≠ 0) {F : Bool × X × ℝ → ℝ}
    (hF : Integrable F (Q[|{w : Bool × X × ℝ | w.1 = true}])) :
    Integrable (fun w ↦ if w.1 then F w else 0) Q := by
  have hS : MeasurableSet {w : Bool × X × ℝ | w.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  have hres : Q {w | w.1 = true} • Q[|{w : Bool × X × ℝ | w.1 = true}] =
      Q.restrict {w | w.1 = true} := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hQS (measure_ne_top _ _),
      one_smul]
  have := (integrable_indicator_iff hS).2 (hres ▸ hF.smul_measure (measure_ne_top _ _))
  refine this.congr (ae_of_all _ fun w ↦ ?_)
  simp [indicator_apply]

/-- A nonzero finite law, missing at random with propensity `π₀ ≥ δ > 0`, observes the response
with positive probability: `Q(R = 1) = E π₀(X) ≥ δ Q(univ) > 0`. -/
private theorem measureReal_true_ne_zero {Q : Measure (Bool × X × ℝ)} [IsFiniteMeasure Q]
    (hQ0 : Q ≠ 0) {π₀ : X → ℝ} (hmar : IsMissingAtRandom Q π₀) {δ : ℝ} (hδ : 0 < δ)
    (hπ₀ : ∀ x, δ ≤ π₀ x) : Q.real {w | w.1 = true} ≠ 0 := by
  have hπi : Integrable (fun w : Bool × X × ℝ ↦ π₀ w.2.1) Q :=
    .of_mem_Icc 0 1 (hmar.measurable.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun w ↦ ⟨hmar.nonneg _, hmar.le_one _⟩)
  have h1 := hmar.measureReal_eq MeasurableSet.univ
  simp only [mem_univ, and_true, ofPred_true, setIntegral_univ] at h1
  have h2 : ∫ _ : Bool × X × ℝ, δ ∂Q ≤ ∫ w, π₀ w.2.1 ∂Q :=
    integral_mono (integrable_const δ) hπi fun w ↦ hπ₀ w.2.1
  have h3 : 0 < Q.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hQ0) (measure_ne_top _ _)
  rw [integral_const, smul_eq_mul] at h2
  rw [h1]
  exact ((mul_pos h3 hδ).trans_le h2).ne'

/-- Under a finite law `μ` with `Y` integrable, the regression
`m(x) = ∫ y d(condDistrib Y X μ)(x)` satisfies `E[Y h(X)] = E[m(X) h(X)]` for every bounded
measurable `h`, and `m(X)` is integrable: `m(X)` is a version of `E[Y | X]`. -/
private theorem integral_mul_eq_integral_condDistrib_mul (μ : Measure (Bool × X × ℝ))
    [IsFiniteMeasure μ] (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) μ) {h : X → ℝ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) :
    Integrable (fun w : Bool × X × ℝ ↦
        ∫ y, y ∂condDistrib (fun o : Bool × X × ℝ ↦ o.2.2) (fun o ↦ o.2.1) μ w.2.1) μ ∧
      ∫ w, w.2.2 * h w.2.1 ∂μ = ∫ w, (∫ y, y ∂condDistrib (fun o : Bool × X × ℝ ↦ o.2.2)
        (fun o ↦ o.2.1) μ w.2.1) * h w.2.1 ∂μ := by
  have hle : MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance ≤
      (inferInstance : MeasurableSpace (Bool × X × ℝ)) :=
    (measurable_fst.comp measurable_snd).comap_le
  have hce := condExp_ae_eq_integral_condDistrib' (μ := μ)
    (X := fun w : Bool × X × ℝ ↦ w.2.1) (measurable_fst.comp measurable_snd) hY
  refine ⟨integrable_condExp.congr hce, ?_⟩
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ)
    (m := MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance)
    (f := fun w : Bool × X × ℝ ↦ h w.2.1) (g := fun w ↦ w.2.2)
    (hh.comp (comap_measurable (fun w : Bool × X × ℝ ↦ w.2.1))).stronglyMeasurable
    (hY.bdd_mul (hh.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun w ↦ hC _)) hY
  rw [show (fun w : Bool × X × ℝ ↦ w.2.2 * h w.2.1) = fun w ↦ h w.2.1 * w.2.2 from
    funext fun _ ↦ mul_comm _ _, ← integral_condExp (μ := μ) hle]
  refine integral_congr_ae ?_
  filter_upwards [hpull, hce] with w h1 h2
  simp only [Pi.mul_def] at h1
  rw [h1, h2, mul_comm]

/-- **Identification of a missing mean.** If the full-data law `Q` is missing at random with a
propensity `π₀ ≥ δ > 0` and the response is integrable, the identified mean of the observed law
`Q.map observe` is the full-data mean `E Y`. -/
theorem marMean_map_observe (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    (π₀ : X → ℝ) (hmar : IsMissingAtRandom Q π₀)
    (δ : ℝ) (hδ : 0 < δ) (hπ₀ : ∀ x, δ ≤ π₀ x)
    (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q) :
    marMean (Q.map observe) = ∫ w, w.2.2 ∂Q := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp [marMean_def]
  set S : Set (Bool × X × ℝ) := {w | w.1 = true}
  have hQSr : Q.real S ≠ 0 := measureReal_true_ne_zero hQ0 hmar hδ hπ₀
  have hQS : Q S ≠ 0 := fun h ↦ hQSr (by simp [measureReal_def, h])
  set μ := Q[|S]
  set m : X → ℝ := fun x ↦ ∫ y, y ∂condDistrib (fun o : Bool × X × ℝ ↦ o.2.2) (fun o ↦ o.2.1) μ x
  have hm : Measurable m := (stronglyMeasurable_id.integral_kernel).measurable
  have hmarm : marMean (Q.map observe) = ∫ w, m w.2.1 ∂Q := by
    simp only [marMean_def, cond_map_observe]
    change ∫ o, m o.2.1 ∂(Q.map observe) = _
    rw [integral_map (f := fun o : Bool × X × ℝ ↦ m o.2.1) measurable_observe.aemeasurable
      (hm.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable]
    simp [observe_def]
  set h : X → ℝ := fun x ↦ (π₀ x)⁻¹
  have hh : Measurable h := hmar.measurable.inv
  have hhb (x : X) : ‖h x‖ ≤ δ⁻¹ := by
    rw [norm_inv, Real.norm_of_nonneg (hδ.le.trans (hπ₀ x))]
    exact inv_anti₀ hδ (hπ₀ x)
  have hYμ : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) μ :=
    hY.restrict.smul_measure (ENNReal.inv_ne_top.2 hQS)
  obtain ⟨hmμ, hkey⟩ := integral_mul_eq_integral_condDistrib_mul μ hYμ hh hhb
  have hYh := hYμ.mul_bdd (hh.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ hhb w.2.1)
  have hmh := hmμ.mul_bdd (hh.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ hhb w.2.1)
  have hcond (F : Bool × X × ℝ → ℝ) :
      ∫ w, (if w.1 then F w else 0) ∂Q = Q.real S * ∫ w, F w ∂μ := by
    rw [integral_cond_eq, mul_inv_cancel_left₀ hQSr]
  have hYe := hmar.integral_ite_eq (g := fun z ↦ z.2 * h z.1)
    (measurable_snd.mul (hh.comp measurable_fst)) (integrable_ite_of_integrable_cond Q hQS hYh)
  have hme := hmar.integral_ite_eq (g := fun z ↦ m z.1 * h z.1)
    ((hm.comp measurable_fst).mul (hh.comp measurable_fst))
    (integrable_ite_of_integrable_cond Q hQS hmh)
  have hinv (x : X) (a : ℝ) : π₀ x * (a * h x) = a := by
    simp only [h]
    field_simp [(hδ.trans_le (hπ₀ x)).ne']
  simp only [hinv] at hYe hme
  rw [hmarm, ← hYe, ← hme, hcond, hcond, hkey]

end TauCeti
