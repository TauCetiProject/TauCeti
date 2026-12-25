/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Statistics.MissingData.MissingAtRandom
import TauCeti.Probability.Kernel.CondDistrib.Integral

/-!
# Identification of the mean of a response missing at random

For a law `P` of observed data `(R, X, R Y)`, the identified mean `marMean P` is
`∫ E_{P[| R = 1]}[Y | X = x] dP(x)`: the regression of the response on the covariate among the
observed, through Mathlib's `ProbabilityTheory.condDistrib` under the conditioned law
`P[| R = 1]`, integrated over the law of the covariate. When the full-data law `Q` is missing at
random with an almost everywhere positive propensity and `Y` is integrable, the
identified mean of the observed law `Q.map observe` is the full-data mean `E Y`.

The proof weights by the inverse propensity. Under `Q[| R = 1]`, which is also the observed law
conditioned on `R = 1`, the regression `m(X)` is a version of `E[Y | X]`, so
`E[R Y / π₀(X)] = E[R m(X) / π₀(X)]`; by missingness at random the two sides are `E Y` and
`E m(X)`.

## Main definitions

* `TauCeti.marMean P`: the identified mean of a response missing at random.

## Main results

* `TauCeti.marMean_map_observe`: under missingness at random with almost everywhere
  positive propensity, `marMean (Q.map observe) = E Y`.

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

/-- **Identification of a missing mean.** If the full-data law `Q` is missing at random with an
almost everywhere positive propensity and the response is integrable, the identified mean of the
observed law `Q.map observe` is the full-data mean `E Y`. -/
theorem marMean_map_observe (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    (π₀ : X → ℝ) (hmar : IsMissingAtRandom Q π₀)
    (hπ₀ : ∀ᵐ w ∂Q, 0 < π₀ w.2.1)
    (hY : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) Q) :
    marMean (Q.map observe) = ∫ w, w.2.2 ∂Q := by
  set S : Set (Bool × X × ℝ) := {w | w.1 = true}
  set μ := Q[|S]
  set m : X → ℝ := fun x ↦ ∫ y, y ∂condDistrib (fun o : Bool × X × ℝ ↦ o.2.2) (fun o ↦ o.2.1) μ x
  have hm : Measurable m := (stronglyMeasurable_id.integral_kernel).measurable
  have hmarm : marMean (Q.map observe) = ∫ w, m w.2.1 ∂Q := by
    simp only [marMean_def, cond_map_observe]
    -- Fold the regression under Q[|S] back into m so integral_map uses hm.
    change ∫ o, m o.2.1 ∂(Q.map observe) = _
    rw [integral_map (f := fun o : Bool × X × ℝ ↦ m o.2.1) measurable_observe.aemeasurable
      (hm.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable]
    simp [observe_def]
  set h : X → ℝ := fun x ↦ (π₀ x)⁻¹
  have hh : Measurable h := hmar.measurable.inv
  have hYμ : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) μ :=
    (integrable_cond_iff (measure_ne_top Q S)).2 hY.integrableOn
  have hX : Measurable (fun w : Bool × X × ℝ ↦ w.2.1) := measurable_fst.comp measurable_snd
  have hinv (g : X × ℝ → ℝ) :
      (fun w ↦ π₀ w.2.1 * (g w.2 * h w.2.1)) =ᵐ[Q] fun w ↦ g w.2 := by
    filter_upwards [hπ₀] with w hw
    simp only [h]
    field_simp [hw.ne']
  have hYh : Integrable (fun w ↦ w.2.2 * h w.2.1) μ :=
    (hmar.integrable_cond_iff (measurable_snd.mul (hh.comp measurable_fst))).2
      (hY.congr (hinv Prod.snd).symm)
  have hmh : Integrable (fun w ↦ m w.2.1 * h w.2.1) μ := by
    refine integrable_condExp.congr ((condExp_mul_of_aestronglyMeasurable_right
      (hh.stronglyMeasurable.aestronglyMeasurable.comp_ae_measurable' hX.aemeasurable)
      hYh hYμ).trans ?_)
    exact (condExp_ae_eq_integral_condDistrib' hX hYμ).mul (Filter.EventuallyEq.rfl)
  have hkey : ∫ w, m w.2.1 * h w.2.1 ∂μ = ∫ w, w.2.2 * h w.2.1 ∂μ :=
    integral_condDistrib_smul hX hYμ hh.stronglyMeasurable.aestronglyMeasurable hYh
  have hYe := hmar.toNNReal_smul_integral_cond_eq (fun z ↦ z.2 * h z.1)
    (measurable_snd.mul (hh.comp measurable_fst)) hYh
  have hme := hmar.toNNReal_smul_integral_cond_eq (fun z ↦ m z.1 * h z.1)
    ((hm.comp measurable_fst).mul (hh.comp measurable_fst)) hmh
  rw [hmarm, ← integral_congr_ae (hinv Prod.snd), ← integral_congr_ae (hinv (fun z ↦ m z.1)),
    ← hYe, ← hme, hkey]

end TauCeti
