/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Statistics.MissingData.MissingAtRandom
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Kernel.CondDistrib.Integral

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

private theorem measurableSet_fst_eq_true :
    MeasurableSet {w : Bool × X × ℝ | w.1 = true} :=
  measurable_fst (measurableSet_singleton true)

/-- The observed law conditioned on `R = 1` is the full-data law conditioned on `R = 1`: on that
event `observe` is the identity. -/
theorem cond_map_observe (Q : Measure (Bool × X × ℝ)) :
    (Q.map observe)[|{o | o.1 = true}] = Q[|{w : Bool × X × ℝ | w.1 = true}] := by
  have hS := measurableSet_fst_eq_true (X := X)
  have hpre : observe ⁻¹' {o : Bool × X × ℝ | o.1 = true} = {w | w.1 = true} := by
    ext w
    simp [observe_def]
  rw [← map_cond_preimage measurable_observe.aemeasurable hS.nullMeasurableSet, hpre]
  refine (Measure.map_congr (ae_cond_of_forall_mem hS ?_)).trans Measure.map_id
  rintro ⟨r, x, y⟩ (hr : r = true)
  simp [hr]

/-- Under missingness at random, the mass of the observation event times the conditional
mean of `g(X, Y)` on that event equals the integral of `π₀(X) g(X, Y)` under the full law. -/
theorem IsMissingAtRandom.toNNReal_smul_integral_cond_eq
    {Q : Measure (Bool × X × ℝ)} [IsFiniteMeasure Q] {π₀ : X → ℝ}
    (hmar : IsMissingAtRandom Q π₀) (g : X × ℝ → ℝ) (hg : Measurable g)
    (hi : Integrable (fun w ↦ g w.2) (Q[|{w | w.1 = true}])) :
    (Q {w | w.1 = true}).toNNReal • ∫ w, g w.2 ∂(Q[|{w | w.1 = true}]) =
      ∫ w, π₀ w.2.1 * g w.2 ∂Q := by
  set S : Set (Bool × X × ℝ) := {w | w.1 = true}
  have hS : MeasurableSet S := measurableSet_fst_eq_true
  rw [Q.toNNReal_smul_integral_cond_eq_setIntegral S _ (measure_ne_top Q S),
    ← integral_indicator hS]
  have hi' := (integrable_indicator_iff hS).2 ((integrable_cond_iff (measure_ne_top Q S)).1 hi)
  have hind : S.indicator (fun w ↦ g w.2) = fun w ↦ if w.1 then g w.2 else 0 := by
    ext w
    simp [S, indicator_apply]
  rw [hind] at hi' ⊢
  exact hmar.integral_ite_eq hg hi'

/-- **Identification of a missing mean.** If the full-data law `Q` is missing at random with a
propensity `π₀ ≥ δ > 0` and the response is integrable, the identified mean of the observed law
`Q.map observe` is the full-data mean `E Y`. -/
theorem marMean_map_observe (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    (π₀ : X → ℝ) (hmar : IsMissingAtRandom Q π₀)
    (δ : ℝ) (hδ : 0 < δ) (hπ₀ : ∀ x, δ ≤ π₀ x)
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
  have hhb (x : X) : ‖h x‖ ≤ δ⁻¹ := by
    rw [norm_inv, Real.norm_of_nonneg (hδ.le.trans (hπ₀ x))]
    exact inv_anti₀ hδ (hπ₀ x)
  have hYμ : Integrable (fun w : Bool × X × ℝ ↦ w.2.2) μ :=
    (integrable_cond_iff (measure_ne_top Q S)).2 hY.integrableOn
  have hX : Measurable (fun w : Bool × X × ℝ ↦ w.2.1) := measurable_fst.comp measurable_snd
  have hmμ : Integrable (fun w ↦ m w.2.1) μ :=
    integrable_condExp.congr (condExp_ae_eq_integral_condDistrib' hX hYμ)
  have hYh := hYμ.mul_bdd (hh.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ hhb w.2.1)
  have hmh := hmμ.mul_bdd (hh.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ hhb w.2.1)
  have hkey : ∫ w, m w.2.1 * h w.2.1 ∂μ = ∫ w, w.2.2 * h w.2.1 ∂μ :=
    integral_condDistrib_smul hX hYμ hh.stronglyMeasurable hYh
  have hYe := hmar.toNNReal_smul_integral_cond_eq (fun z ↦ z.2 * h z.1)
    (measurable_snd.mul (hh.comp measurable_fst)) hYh
  have hme := hmar.toNNReal_smul_integral_cond_eq (fun z ↦ m z.1 * h z.1)
    ((hm.comp measurable_fst).mul (hh.comp measurable_fst)) hmh
  have hinv (x : X) (a : ℝ) : π₀ x * (a * h x) = a := by
    simp only [h]
    field_simp [(hδ.trans_le (hπ₀ x)).ne']
  simp only [hinv] at hYe hme
  rw [hmarm, ← hYe, ← hme, hkey]

end TauCeti
