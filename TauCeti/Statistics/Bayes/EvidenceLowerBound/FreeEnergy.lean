/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
public import TauCeti.Statistics.MissingData.EM
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The free-energy view of EM

Fix the observed data of a missing-data model. The missing part ranges over a measurable space
`Z` with a reference measure `ρ`, and `f θ z` is the complete-data density at the parameter `θ`
(the setting of `MeasureTheory.Measure.missingLaw`). For an integrable and almost everywhere
nonnegative `f θ`, the joint measure `p_θ = ρ.withDensity (f θ)` is finite, its total mass is the
observed-data likelihood `L(θ) = obsLikelihood ρ f θ`, and its normalization is the conditional law
`missingLaw ρ f θ` of the missing part (`MeasureTheory.Measure.missingLaw_eq_inv_smul_withDensity`).
Neal and Hinton's function `F(q, θ)` is the evidence lower bound `elbo p_θ q` of a law `q` of the
missing part.

The *E-step identity* is the evidence lower bound identity for `p_θ`: for a probability measure
`q ≪ p_θ` with `log (dp_θ/dq)` integrable under `q`,

  `F(q, θ) + KL(q ‖ missingLaw ρ f θ) = log L(θ)`,

so `F(q, θ) ≤ log L(θ)`, with equality exactly when `q` is the conditional law of the missing part.
When `f θ` is almost everywhere positive, every `q ≪ ρ` satisfies `q ≪ p_θ`.

On a finite space of missing values with measurable singletons, a finite reference measure `ρ` and
almost everywhere positive complete-data densities, every integrability condition holds, and the
pairs `(q⋆, θ⋆)` maximizing `F` jointly over the probability measures `q ≪ ρ` and the parameters
`θ ∈ Θ` are exactly the pairs formed by a maximizer `θ⋆` of the observed-data log-likelihood over
`Θ` and its conditional law `q⋆ = missingLaw ρ f θ⋆`
(`MeasureTheory.Measure.elbo_le_iff_obsLogLikelihood_le`).

## Main results

* `MeasureTheory.Measure.elbo_withDensity_add_toReal_klDiv_missingLaw`: the E-step identity.
* `MeasureTheory.Measure.elbo_withDensity_le_obsLogLikelihood`: `F(q, θ) ≤ log L(θ)`.
* `MeasureTheory.Measure.elbo_withDensity_eq_obsLogLikelihood_iff`: equality holds exactly when
  `q = missingLaw ρ f θ`.
* `MeasureTheory.Measure.elbo_withDensity_missingLaw`: `F(missingLaw ρ f θ, θ) = log L(θ)`.
* `MeasureTheory.Measure.elbo_le_iff_obsLogLikelihood_le`: the global maxima of `F` on a finite
  space of missing values.

## Implementation notes

`Real.log 0 = 0` and the Bochner integral of a non-integrable function is `0`, so the hypotheses
cannot be dropped. Without `q ≪ ρ`, for `ρ = δ₀`, `f θ = 1/2` and `q = δ₁` on `{0, 1}`, the
bound `F(q, θ)` is the junk value `Real.log 0 = 0`, above `log L(θ) = log (1/2)`. Without
positivity, for `ρ` the counting measure, `f θ = (0, 1)` and `q` uniform on `{0, 1}`,
`F(q, θ) = (1/2) log 2 > 0 = log L(θ)`.

## References

* Radford M. Neal and Geoffrey E. Hinton, *A view of the EM algorithm that justifies incremental,
  sparse, and other variants*, in M. I. Jordan (ed.), *Learning in Graphical Models*, Kluwer,
  1998, 355–368: eqs. (2)–(3) and Lemma 1, p. 4; Theorem 2, p. 6.
-/

public section

open MeasureTheory InformationTheory TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E Z : Type*} [MeasurableSpace Z] {ρ q : Measure Z} {f : E → Z → ℝ} {θ : E}

/-- **The E-step identity.** Let `f θ` be an integrable and almost everywhere nonnegative
complete-data density, `p_θ = ρ.withDensity (f θ)` the joint measure, and `q ≪ p_θ` a probability
measure with `log (dp_θ/dq)` integrable under `q`. Then the evidence lower bound `F(q, θ)` of `q`
plus the relative entropy of `q` from the conditional law of the missing part is the observed-data
log-likelihood `log L(θ)`. The relative entropy is finite. When `f θ` is almost everywhere
positive, every `q ≪ ρ` satisfies `q ≪ p_θ`. -/
theorem elbo_withDensity_add_toReal_klDiv_missingLaw [IsProbabilityMeasure q]
    (h0 : 0 ≤ᵐ[ρ] f θ) (hi : Integrable (f θ) ρ)
    (hqp : q ≪ ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z))
    (hlog : Integrable
      (fun z ↦ Real.log (isWeight (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q z)) q) :
    elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q +
        (klDiv q (ρ.missingLaw f θ)).toReal = ρ.obsLogLikelihood f θ := by
  have := isFiniteMeasure_withDensity_ofReal hi.2
  rw [missingLaw_eq_inv_smul_withDensity h0 hi, elbo_add_toReal_klDiv_eq_log hqp hlog,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal (s := Set.univ) (by simpa using h0) .univ
      (by simpa using hi.aemeasurable), setIntegral_univ, obsLogLikelihood_def, obsLikelihood_def]

/-- **The evidence lower bound of the joint measure lies below the observed-data
log-likelihood**: `F(q, θ) ≤ log L(θ)` under the hypotheses of the E-step identity
`MeasureTheory.Measure.elbo_withDensity_add_toReal_klDiv_missingLaw`. -/
theorem elbo_withDensity_le_obsLogLikelihood [IsProbabilityMeasure q]
    (h0 : 0 ≤ᵐ[ρ] f θ) (hi : Integrable (f θ) ρ)
    (hqp : q ≪ ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z))
    (hlog : Integrable
      (fun z ↦ Real.log (isWeight (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q z)) q) :
    elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q ≤ ρ.obsLogLikelihood f θ := by
  have := isFiniteMeasure_withDensity_ofReal hi.2
  rw [obsLogLikelihood_def, obsLikelihood_def, ← setIntegral_univ,
    ← TauCeti.MeasureTheory.measureReal_withDensity_ofReal (s := Set.univ) (by simpa using h0) .univ
      (by simpa using hi.aemeasurable)]
  exact elbo_le_log hqp hlog

/-- Under the hypotheses of the E-step identity, the evidence lower bound `F(q, θ)` of the joint
measure equals the observed-data log-likelihood exactly when `q` is the conditional law of the
missing part. -/
theorem elbo_withDensity_eq_obsLogLikelihood_iff [IsProbabilityMeasure q]
    (h0 : 0 ≤ᵐ[ρ] f θ) (hi : Integrable (f θ) ρ)
    (hqp : q ≪ ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z))
    (hlog : Integrable
      (fun z ↦ Real.log (isWeight (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q z)) q) :
    elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q = ρ.obsLogLikelihood f θ ↔
      q = ρ.missingLaw f θ := by
  have := isFiniteMeasure_withDensity_ofReal hi.2
  rw [missingLaw_eq_inv_smul_withDensity h0 hi, ← elbo_eq_log_iff hqp hlog,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal (s := Set.univ) (by simpa using h0) .univ
      (by simpa using hi.aemeasurable), setIntegral_univ, obsLogLikelihood_def, obsLikelihood_def]

/-- At the conditional law `q = missingLaw ρ f θ` of the missing part, the evidence lower bound of
the joint measure `p_θ = ρ.withDensity (f θ)` is the observed-data log-likelihood,
`F(q, θ) = log L(θ)`, for an almost everywhere nonnegative `f θ`. When `L(θ) = 0` both sides are
`0`; otherwise `log (dp_θ/dq)` is almost everywhere the constant `log L(θ)`. -/
theorem elbo_withDensity_missingLaw (h0 : 0 ≤ᵐ[ρ] f θ) :
    elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) (ρ.missingLaw f θ) =
      ρ.obsLogLikelihood f θ := by
  by_cases hL : ρ.obsLikelihood f θ = 0
  · rw [missingLaw_of_obsLikelihood_eq_zero hL, elbo_zero_right, obsLogLikelihood_def, hL,
      Real.log_zero]
  have hi : Integrable (f θ) ρ :=
    Integrable.of_integral_ne_zero (obsLikelihood_def (ρ := ρ) θ ▸ hL)
  have := isProbabilityMeasure_missingLaw h0 hL
  have := isFiniteMeasure_withDensity_ofReal hi.2
  have hmass : (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) Set.univ ≠ 0 := by
    rw [withDensity_ofReal_apply_univ h0 hi]
    exact ENNReal.ofReal_ne_zero_iff.2 ((obsLikelihood_nonneg h0).lt_of_ne' hL)
  -- The conditional law is a multiple `c • p_θ` of the joint measure, so the log-weight
  -- `log (dp_θ / d(c • p_θ))` is almost everywhere the constant `-log c = log L(θ)`.
  have hq := missingLaw_eq_inv_smul_withDensity h0 hi
  set p := ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)
  have hconst : llr p (ρ.missingLaw f θ) =ᵐ[ρ.missingLaw f θ]
      fun _ ↦ -Real.log (p Set.univ)⁻¹.toReal := by
    rw [hq]
    refine smul_absolutelyContinuous.ae_le ?_
    filter_upwards [llr_smul_right AbsolutelyContinuous.rfl _
      (ENNReal.inv_ne_zero.2 (measure_ne_top p _)) (ENNReal.inv_ne_top.2 hmass), llr_self p]
      with z hz hz'
    rw [hz, hz', Pi.zero_apply, zero_sub]
  rw [elbo_eq_integral_llr, integral_congr_ae hconst, integral_const, probReal_univ, one_smul,
    ENNReal.toReal_inv, Real.log_inv, neg_neg, withDensity_ofReal_apply_univ h0 hi,
    ENNReal.toReal_ofReal (obsLikelihood_nonneg h0), obsLogLikelihood_def]

section Finite

variable [Finite Z] [MeasurableSingletonClass Z] [IsFiniteMeasure ρ] {Θ : Set E}

/-- **The global maxima of the free energy** (Neal–Hinton, Theorem 2, global part, with its
converse). On a finite space of missing values with measurable singletons, a finite reference
measure `ρ` and complete-data densities `f θ` that are almost everywhere positive for every
`θ ∈ Θ`, let `q⋆ ≪ ρ` be a probability measure and `θ⋆ ∈ Θ`. Then `(q⋆, θ⋆)` maximizes the
evidence lower bound `F(q, θ)` of the joint measure `ρ.withDensity (f θ)` over all probability
measures `q ≪ ρ` and all `θ ∈ Θ` if and only if `θ⋆` maximizes the observed-data log-likelihood
over `Θ` and `q⋆` is the conditional law of the missing part at `θ⋆`. -/
theorem elbo_le_iff_obsLogLikelihood_le (hpos : ∀ θ ∈ Θ, ∀ᵐ z ∂ρ, 0 < f θ z)
    {qs : Measure Z} [IsProbabilityMeasure qs] (hqs : qs ≪ ρ) {θs : E} (hθs : θs ∈ Θ) :
    (∀ θ ∈ Θ, ∀ q : Measure Z, IsProbabilityMeasure q → q ≪ ρ →
        elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q ≤
          elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θs z)) qs) ↔
      (∀ θ ∈ Θ, ρ.obsLogLikelihood f θ ≤ ρ.obsLogLikelihood f θs) ∧
        qs = ρ.missingLaw f θs := by
  have : NeZero ρ := ⟨fun h ↦ IsProbabilityMeasure.ne_zero qs
    (Measure.absolutelyContinuous_zero_iff.1 (h ▸ hqs))⟩
  -- On a finite space every function is integrable for a finite measure, and positivity of
  -- `f θ` makes every `q ≪ ρ` absolutely continuous with respect to the joint measure.
  have h0 {θ : E} (hθ : θ ∈ Θ) : 0 ≤ᵐ[ρ] f θ := (hpos θ hθ).mono fun _ hz ↦ hz.le
  have hρp {θ : E} (hθ : θ ∈ Θ) : ρ ≪ ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z) :=
    absolutelyContinuous_withDensity_ofReal (Integrable.of_finite (f := f θ)).aemeasurable
      (hpos θ hθ)
  have hle {θ : E} (hθ : θ ∈ Θ) (q : Measure Z) [IsProbabilityMeasure q] (hq : q ≪ ρ) :=
    elbo_withDensity_le_obsLogLikelihood (h0 hθ) .of_finite (hq.trans (hρp hθ)) .of_finite
  have hL {θ : E} (hθ : θ ∈ Θ) : ρ.obsLikelihood f θ ≠ 0 :=
    (obsLikelihood_pos .of_finite (hpos θ hθ)).ne'
  have hm {θ : E} (hθ : θ ∈ Θ) := elbo_withDensity_missingLaw (h0 hθ)
  have hmP {θ : E} (hθ : θ ∈ Θ) := isProbabilityMeasure_missingLaw (h0 hθ) (hL hθ)
  constructor
  · intro hmax
    -- `F(q⋆, θ⋆)` is squeezed between `F(missingLaw θ⋆, θ⋆) = log L(θ⋆)` and `log L(θ⋆)`.
    have heq : elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θs z)) qs =
        ρ.obsLogLikelihood f θs :=
      le_antisymm (hle hθs qs hqs) <| (hm hθs).symm.le.trans <|
        hmax θs hθs _ (hmP hθs) (missingLaw_absolutelyContinuous θs)
    refine ⟨fun θ hθ ↦ ?_,
      (elbo_withDensity_eq_obsLogLikelihood_iff (h0 hθs) .of_finite (hqs.trans (hρp hθs))
        .of_finite).1 heq⟩
    rw [← hm hθ, ← heq]
    exact hmax θ hθ _ (hmP hθ) (missingLaw_absolutelyContinuous θ)
  · rintro ⟨hθmax, rfl⟩ θ hθ q _ hq
    rw [hm hθs]
    exact (hle hθ q hq).trans (hθmax θ hθ)

end Finite

end MeasureTheory.Measure
