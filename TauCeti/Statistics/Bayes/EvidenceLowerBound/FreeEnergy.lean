/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Basic
public import TauCeti.Statistics.MissingData.EM

/-!
# The free-energy view of EM

Fix the observed data. The missing part `z` ranges over a measurable space `Z` with a reference
measure `ρ`, and `f θ z` is the complete-data density at the parameter `θ`
(`TauCeti/Statistics/MissingData/EM.lean`). The *joint measure* at `θ` is
`ρ.withDensity (ofReal ∘ f θ)`: its total mass is the observed-data likelihood
`L(θ) = ∫ f θ dρ` (`MeasureTheory.Measure.withDensity_ofReal_univ_eq_obsLikelihood`) and,
normalized, it is the conditional law of the missing part
(`MeasureTheory.Measure.missingLaw_eq_inv_smul_withDensity`).
So the conditional law is the posterior of a latent-variable model whose evidence is the
likelihood.

Neal and Hinton read EM as the maximization of a single function of a law `q` of the missing part
and the parameter: the evidence lower bound of `q` for the joint measure at `θ`,

  `F(q, θ) = elbo (ρ.withDensity (ofReal ∘ f θ)) q`.

The evidence lower bound identity for this joint measure is the *E-step identity*
`F(q, θ) + KL(q ‖ missingLaw ρ f θ) = log L(θ)`
(`MeasureTheory.Measure.elbo_add_toReal_klDiv_missingLaw_eq_obsLogLikelihood`): `F(q, θ)` lies
below the observed-data log-likelihood, with equality exactly when `q` is the conditional law at
`θ`.

The main result is the global part of Neal and Hinton's Theorem 2, with its converse
(`MeasureTheory.Measure.elbo_le_iff_obsLogLikelihood_le`). On a finite space of missing values,
with a finite reference measure and complete-data densities that are positive almost everywhere,
a pair `(q₀, θ₀)` maximizes `F` over all probability measures `q ≪ ρ` and all parameters `θ ∈ Θ`
if and only if `θ₀` maximizes the observed-data log-likelihood over `Θ` and `q₀` is the
conditional law of the missing part at `θ₀`.

## Main results

* `MeasureTheory.Measure.missingLaw_eq_inv_smul_withDensity`: the conditional law is the joint
  measure divided by its total mass.
* `MeasureTheory.Measure.elbo_add_toReal_klDiv_missingLaw_eq_obsLogLikelihood`: the E-step
  identity.
* `MeasureTheory.Measure.elbo_le_obsLogLikelihood`,
  `MeasureTheory.Measure.elbo_eq_obsLogLikelihood_iff`: `F(q, θ) ≤ log L(θ)`, with equality
  exactly at the conditional law.
* `MeasureTheory.Measure.elbo_le_iff_obsLogLikelihood_le`: the global maximizers of `F`.

## Implementation notes

On a finite space with measurable singletons and a finite reference measure every function is
integrable (`MeasureTheory.Integrable.of_finite`), so the integrability hypotheses of the E-step
identity hold for every probability measure `q ≪ ρ`. That is why the maximization is stated on a
finite space: on a general space a law `q` with non-integrable `log (dp/dq)` has the junk bound
`F(q, θ) = 0`, which can exceed every genuine value. The restriction to `q ≪ ρ` is needed for
the same reason: for `ρ = δ₀`, `f θ = 1/2` and `q = δ₁`, the junk bound `F(q, θ) = Real.log 0 = 0`
exceeds `log L(θ) = log (1/2)`.

## References

* Radford M. Neal and Geoffrey E. Hinton, *A view of the EM algorithm that justifies incremental,
  sparse, and other variants*, in M. I. Jordan (ed.), *Learning in Graphical Models*, Kluwer,
  1998, 355–368: eqs. (2)–(3) and Lemma 1, p. 4; Theorem 2, p. 6 (page numbers of the preprint
  at <https://www.cs.toronto.edu/~radford/ftp/emk.pdf>).
-/

public section

open MeasureTheory InformationTheory TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E Z : Type*} {mZ : MeasurableSpace Z} {ρ q : Measure Z} {f : E → Z → ℝ} {θ : E}

/-! ### The joint measure -/

/-- The joint measure `ρ.withDensity (ofReal ∘ f θ)` has total mass the observed-data likelihood,
for an integrable and almost everywhere nonnegative complete-data density. -/
theorem withDensity_ofReal_univ_eq_obsLikelihood (h : 0 ≤ᵐ[ρ] f θ) (hi : Integrable (f θ) ρ) :
    (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) Set.univ =
      ENNReal.ofReal (ρ.obsLikelihood f θ) := by
  rw [withDensity_apply _ MeasurableSet.univ, restrict_univ, obsLikelihood_def,
    ofReal_integral_eq_lintegral_ofReal hi h]

/-- The joint measure `ρ.withDensity (ofReal ∘ f θ)` has total mass the observed-data likelihood,
read in `ℝ`. -/
theorem measureReal_withDensity_ofReal_univ_eq_obsLikelihood (h : 0 ≤ᵐ[ρ] f θ)
    (hi : Integrable (f θ) ρ) :
    (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)).real Set.univ = ρ.obsLikelihood f θ := by
  rw [measureReal_def, withDensity_ofReal_univ_eq_obsLikelihood h hi,
    ENNReal.toReal_ofReal (obsLikelihood_nonneg h)]

/-- The conditional law of the missing part is the posterior of the joint measure
`ρ.withDensity (ofReal ∘ f θ)`: the joint measure divided by its total mass, the observed-data
likelihood. This also holds when the likelihood vanishes, both sides being then `0`. -/
theorem missingLaw_eq_inv_smul_withDensity (h : 0 ≤ᵐ[ρ] f θ) (hi : Integrable (f θ) ρ) :
    ρ.missingLaw f θ = ((ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) Set.univ)⁻¹ •
      ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z) := by
  rw [withDensity_ofReal_univ_eq_obsLikelihood h hi]
  rcases (obsLikelihood_nonneg h).eq_or_lt with hL | hL
  · -- A vanishing likelihood forces `f θ = 0` almost everywhere, so the joint measure is `0`.
    have hf : f θ =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h hi).1 (by rw [← obsLikelihood_def, hL])
    rw [missingLaw_of_obsLikelihood_eq_zero hL.symm,
      withDensity_congr_ae (g := 0) (hf.mono fun z hz ↦ by simp [hz]), withDensity_zero, smul_zero]
  · rw [missingLaw_def,
      ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hL).ne')]
    congr 1
    funext z
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hL, div_eq_mul_inv, mul_comm]

/-! ### The E-step identity -/

section EStep

variable [IsProbabilityMeasure q]

/-- **The E-step identity.** For a complete-data density `f θ` that is integrable and almost
everywhere positive, and a probability measure `q ≪ ρ` with `log (dp/dq)` integrable under `q`,
where `p = ρ.withDensity (ofReal ∘ f θ)` is the joint measure, the evidence lower bound of `q`
plus the relative entropy of `q` from the conditional law of the missing part is the observed-data
log-likelihood: `F(q, θ) + KL(q ‖ missingLaw ρ f θ) = log L(θ)`. -/
theorem elbo_add_toReal_klDiv_missingLaw_eq_obsLogLikelihood (hi : Integrable (f θ) ρ)
    (hpos : ∀ᵐ z ∂ρ, 0 < f θ z) (hqρ : q ≪ ρ)
    (hlog : Integrable
      (fun z ↦ Real.log (isWeight (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q z)) q) :
    elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q + (klDiv q (ρ.missingLaw f θ)).toReal =
      ρ.obsLogLikelihood f θ := by
  have h : 0 ≤ᵐ[ρ] f θ := hpos.mono fun _ hz ↦ hz.le
  have := isFiniteMeasure_withDensity_ofReal hi.2
  have hqp : q ≪ ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z) :=
    hqρ.trans <| withDensity_absolutelyContinuous' hi.aemeasurable.ennreal_ofReal
      (hpos.mono fun _ hz ↦ by simpa using hz)
  rw [missingLaw_eq_inv_smul_withDensity h hi,
    elbo_add_toReal_klDiv_eq_log hqp hlog,
    measureReal_withDensity_ofReal_univ_eq_obsLikelihood h hi, obsLogLikelihood_def]

/-- The evidence lower bound `F(q, θ)` of a probability measure `q ≪ ρ` for the joint measure at
`θ` lies below the observed-data log-likelihood, under the hypotheses of the E-step identity. -/
theorem elbo_le_obsLogLikelihood (hi : Integrable (f θ) ρ) (hpos : ∀ᵐ z ∂ρ, 0 < f θ z)
    (hqρ : q ≪ ρ)
    (hlog : Integrable
      (fun z ↦ Real.log (isWeight (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q z)) q) :
    elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q ≤ ρ.obsLogLikelihood f θ := by
  rw [← elbo_add_toReal_klDiv_missingLaw_eq_obsLogLikelihood hi hpos hqρ hlog]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Under the hypotheses of the E-step identity, the evidence lower bound `F(q, θ)` equals the
observed-data log-likelihood exactly when `q` is the conditional law of the missing part at
`θ`. -/
theorem elbo_eq_obsLogLikelihood_iff (hi : Integrable (f θ) ρ) (hpos : ∀ᵐ z ∂ρ, 0 < f θ z)
    (hqρ : q ≪ ρ)
    (hlog : Integrable
      (fun z ↦ Real.log (isWeight (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q z)) q) :
    elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q = ρ.obsLogLikelihood f θ ↔
      q = ρ.missingLaw f θ := by
  have h : 0 ≤ᵐ[ρ] f θ := hpos.mono fun _ hz ↦ hz.le
  have := isFiniteMeasure_withDensity_ofReal hi.2
  have hqp : q ≪ ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z) :=
    hqρ.trans <| withDensity_absolutelyContinuous' hi.aemeasurable.ennreal_ofReal
      (hpos.mono fun _ hz ↦ by simpa using hz)
  rw [missingLaw_eq_inv_smul_withDensity h hi, obsLogLikelihood_def,
    ← measureReal_withDensity_ofReal_univ_eq_obsLikelihood h hi]
  exact elbo_eq_log_iff hqp hlog

end EStep

/-! ### Global maxima of the free energy -/

section Finite

variable [Finite Z] [MeasurableSingletonClass Z] [IsFiniteMeasure ρ]

/-- **The global maxima of the free energy** (Neal–Hinton, Theorem 2). Let the space of missing
values be finite with measurable singletons, the reference measure `ρ` finite, and the
complete-data density `f θ` positive `ρ`-almost everywhere for every `θ ∈ Θ`. A probability
measure `q₀ ≪ ρ` and a parameter `θ₀ ∈ Θ` maximize the evidence lower bound
`F(q, θ) = elbo (ρ.withDensity (ofReal ∘ f θ)) q` over all probability measures `q ≪ ρ` and all
`θ ∈ Θ` if and only if `θ₀` maximizes the observed-data log-likelihood over `Θ` and `q₀` is the
conditional law of the missing part at `θ₀`. -/
theorem elbo_le_iff_obsLogLikelihood_le {Θ : Set E} {θ₀ : E} {q₀ : Measure Z}
    [IsProbabilityMeasure q₀] (hq₀ : q₀ ≪ ρ) (hθ₀ : θ₀ ∈ Θ)
    (hpos : ∀ θ ∈ Θ, ∀ᵐ z ∂ρ, 0 < f θ z) :
    (∀ q : Measure Z, IsProbabilityMeasure q → q ≪ ρ → ∀ θ ∈ Θ,
        elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q ≤
          elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ₀ z)) q₀) ↔
      (∀ θ ∈ Θ, ρ.obsLogLikelihood f θ ≤ ρ.obsLogLikelihood f θ₀) ∧
        q₀ = ρ.missingLaw f θ₀ := by
  have : NeZero ρ := ⟨measure_univ_pos.1 (hq₀.pos_mono (measure_univ_pos.2 (NeZero.ne q₀)))⟩
  -- On a finite space every function is integrable, so the E-step identity applies to every
  -- probability measure `q ≪ ρ`; at the conditional law it gives `F = log L`.
  have hle (θ : E) (hθ : θ ∈ Θ) (q : Measure Z) [IsProbabilityMeasure q] (hq : q ≪ ρ) :
      elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) q ≤ ρ.obsLogLikelihood f θ :=
    elbo_le_obsLogLikelihood .of_finite (hpos θ hθ) hq .of_finite
  have hprob (θ : E) (hθ : θ ∈ Θ) : IsProbabilityMeasure (ρ.missingLaw f θ) :=
    isProbabilityMeasure_missingLaw_of_pos .of_finite (hpos θ hθ)
  have heq (θ : E) (hθ : θ ∈ Θ) :
      elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ z)) (ρ.missingLaw f θ) =
        ρ.obsLogLikelihood f θ :=
    have := hprob θ hθ
    (elbo_eq_obsLogLikelihood_iff .of_finite (hpos θ hθ) (missingLaw_absolutelyContinuous θ)
      .of_finite).2 rfl
  constructor
  · intro hmax
    -- `F(q₀, θ₀)` lies between `F(missingLaw θ₀, θ₀) = log L(θ₀)` and `log L(θ₀)`.
    have hstar : elbo (ρ.withDensity fun z ↦ ENNReal.ofReal (f θ₀ z)) q₀ =
        ρ.obsLogLikelihood f θ₀ :=
      le_antisymm (hle θ₀ hθ₀ q₀ hq₀) <| (heq θ₀ hθ₀).symm.trans_le <|
        hmax _ (hprob θ₀ hθ₀) (missingLaw_absolutelyContinuous θ₀) θ₀ hθ₀
    refine ⟨fun θ hθ ↦ ?_,
      (elbo_eq_obsLogLikelihood_iff .of_finite (hpos θ₀ hθ₀) hq₀ .of_finite).1 hstar⟩
    rw [← heq θ hθ, ← hstar]
    exact hmax _ (hprob θ hθ) (missingLaw_absolutelyContinuous θ) θ hθ
  · rintro ⟨hL, rfl⟩ q _ hq θ hθ
    rw [heq θ₀ hθ₀]
    exact (hle θ hθ q hq).trans (hL θ hθ)

end Finite

end MeasureTheory.Measure
