/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.Completeness.Basic
public import TauCeti.Statistics.Estimation.Unbiased

/-!
# Lehmann–Scheffé uniqueness

`TauCeti.ae_eq_of_isCompleteStatistic_of_isUnbiasedEstimator` uses completeness
and unbiasedness to show that two functions of a complete statistic estimating
the same target agree almost everywhere under each model law.
-/

public section

open MeasureTheory

namespace TauCeti

/-- Measurable functions `f` and `g` of a complete statistic `T` that give unbiased
estimators of the same target `m` agree on `T` almost everywhere under each `P θ`.
This is the uniqueness step in Schervish, *Theory of Statistics*, Theorem 5.5. -/
theorem ae_eq_of_isCompleteStatistic_of_isUnbiasedEstimator
    {Θ X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {P : Θ → Measure X} {T : X → S} {f g : S → ℝ} {m : Θ → ℝ}
    (hT : IsCompleteStatistic P T) (hf : Measurable f) (hg : Measurable g)
    (h₁ : IsUnbiasedEstimator P (f ∘ T) m) (h₂ : IsUnbiasedEstimator P (g ∘ T) m)
    (θ : Θ) : f ∘ T =ᵐ[P θ] g ∘ T := by
  have hdiff : IsUnbiasedEstimator P (fun x ↦ f (T x) - g (T x)) (fun θ ↦ m θ - m θ) :=
    h₁.sub h₂
  have hzero : ∀ θ, ∫ x, (f (T x) - g (T x)) ∂P θ = 0 := fun θ ↦
    (hdiff.integral_eq θ).trans (sub_self (m θ))
  have hae : ∀ᵐ x ∂P θ, f (T x) - g (T x) = 0 :=
    hT.ae_eq_zero (hf.sub hg) hdiff.integrable hzero θ
  exact hae.mono fun _ hx ↦ sub_eq_zero.mp hx

end TauCeti
