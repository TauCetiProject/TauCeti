/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.MutuallySingular
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Microergodic parameters

For a family of laws `P θ` of a random field, indexed by a parameter `θ`, a function `h` of the
parameter is *microergodic* when laws at parameters with different values of `h` are mutually
singular. Matheron called a parameter microergodic when it can be estimated consistently from a
single realization observed on a bounded region; Stein makes the notion precise in the measure
theoretic form above. Under fixed-domain (infill) sampling, Gaussian laws with different
covariance parameters are often equivalent, and this is what makes some parameters impossible to
estimate consistently while functions of them remain microergodic.

Consistency implies microergodicity: a function of the parameter with an estimator that is
consistent at every parameter is microergodic. Consequently, when a nonzero law is absolutely
continuous with respect to another, no estimator is consistent at both for a function of the
parameter that differs between them. Consistency means convergence in measure (in probability
for probability laws) along a countably generated filter, such as `atTop` on `ℕ`; the
estimators need not be measurable.

## Main definitions

* `TauCeti.IsMicroergodic P h`: laws `P θ` and `P θ'` with `h θ ≠ h θ'` are mutually singular.

## Main results

* `TauCeti.isMicroergodic_of_tendstoInMeasure`: a function of the parameter that has a
  consistent estimator is microergodic.
* `TauCeti.IsMicroergodic.eq_of_absolutelyContinuous`: a microergodic function takes the same
  value at two parameters when the law at one is nonzero and absolutely continuous with respect
  to the law at the other.
* `TauCeti.not_consistent_of_absolutelyContinuous`: if `P θ₁ ≪ P θ₀`, `P θ₁ ≠ 0` and
  `h θ₀ ≠ h θ₁`, no estimator converges in measure to `h θ₀` under `P θ₀` and to `h θ₁` under
  `P θ₁`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §6.2,
  p. 163.
* H. Zhang, Inconsistent estimation and asymptotically equal interpolations in model-based
  geostatistics, *Journal of the American Statistical Association* 99 (2004), 250–261, p. 252
  and Appendix, p. 260.
-/

public section

open Filter MeasureTheory

namespace TauCeti

variable {Ω Θ α β ι : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω} {h : Θ → α}

/-- A function `h` of the parameter of a family of laws `P θ` is *microergodic* when the laws at
any two parameters with different values of `h` are mutually singular. -/
def IsMicroergodic (P : Θ → Measure Ω) (h : Θ → α) : Prop :=
  ∀ θ θ', h θ ≠ h θ' → P θ ⟂ₘ P θ'

theorem isMicroergodic_iff :
    IsMicroergodic P h ↔ ∀ θ θ', h θ ≠ h θ' → P θ ⟂ₘ P θ' :=
  Iff.rfl

/-- Laws at parameters with different values of a microergodic function are mutually
singular. -/
theorem IsMicroergodic.mutuallySingular (hP : IsMicroergodic P h) {θ θ' : Θ}
    (hne : h θ ≠ h θ') : P θ ⟂ₘ P θ' :=
  hP θ θ' hne

/-- A constant function of the parameter is microergodic, vacuously. -/
theorem isMicroergodic_const (P : Θ → Measure Ω) (a : α) : IsMicroergodic P fun _ ↦ a :=
  fun _ _ hne ↦ absurd rfl hne

/-- A function of a microergodic function of the parameter is microergodic. -/
theorem IsMicroergodic.comp (hP : IsMicroergodic P h) (g : α → β) : IsMicroergodic P (g ∘ h) :=
  fun _ _ hne ↦ hP.mutuallySingular fun heq ↦ hne (congrArg g heq)

/-- A microergodic function takes the same value at two parameters when the law at the second is
nonzero and absolutely continuous with respect to the law at the first. In particular a function
that differs between two equivalent probability laws of the family is not microergodic. -/
theorem IsMicroergodic.eq_of_absolutelyContinuous (hP : IsMicroergodic P h) {θ₀ θ₁ : Θ}
    [NeZero (P θ₁)] (hac : P θ₁ ≪ P θ₀) : h θ₀ = h θ₁ := by
  by_contra hne
  exact NeZero.ne (P θ₁) <|
    Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac (hP.mutuallySingular hne).symm

/-- Consistency implies microergodicity: if one family of estimators converges in measure to
`h θ` under every law `P θ`, along a countably generated filter, then `h` is microergodic. No
measurability of the estimators is needed. -/
theorem isMicroergodic_of_tendstoInMeasure [EMetricSpace α] {u : Filter ι} [NeBot u]
    [IsCountablyGenerated u] (est : ι → Ω → α)
    (hest : ∀ θ, TendstoInMeasure (P θ) est u fun _ ↦ h θ) : IsMicroergodic P h :=
  fun θ θ' hne ↦ (hest θ).mutuallySingular (hest θ') (ae_of_all _ fun _ ↦ hne)

/-- No consistency under absolute continuity: if the law `P θ₁` is nonzero and absolutely
continuous with respect to `P θ₀`, and `h θ₀ ≠ h θ₁`, then no family of estimators converges in
measure, along a countably generated filter, to `h θ₀` under `P θ₀` and to `h θ₁` under `P θ₁`.
Exchanging `θ₀` and `θ₁` covers `P θ₀ ≪ P θ₁`. -/
theorem not_consistent_of_absolutelyContinuous [EMetricSpace α] {u : Filter ι} [NeBot u]
    [IsCountablyGenerated u] (P : Θ → Measure Ω) (h : Θ → α) {θ₀ θ₁ : Θ} [NeZero (P θ₁)]
    (hac : P θ₁ ≪ P θ₀) (hne : h θ₀ ≠ h θ₁) (est : ι → Ω → α) :
    ¬ (TendstoInMeasure (P θ₀) est u (fun _ ↦ h θ₀) ∧
      TendstoInMeasure (P θ₁) est u (fun _ ↦ h θ₁)) := by
  rintro ⟨h₀, h₁⟩
  exact NeZero.ne (P θ₁) <| Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
    (h₀.mutuallySingular h₁ (ae_of_all _ fun _ ↦ hne)).symm

end TauCeti
