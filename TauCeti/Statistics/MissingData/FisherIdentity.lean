/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.Calculus.Gradient.ParametricIntegral
public import TauCeti.Statistics.MissingData.EM
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fisher's identity for the EM algorithm

The setting is that of `TauCeti.Statistics.MissingData.EM`: the observed data are fixed, the
missing part `z` ranges over a measurable space `Z` with a reference measure `ρ`, and `f θ z` is
the complete-data density, now for a parameter `θ` in a real Hilbert space `E` (in applications
a Euclidean space). The **complete-data score** is the gradient in `θ` of the complete-data
log-likelihood, `S(θ, z) = ∇_θ log f θ z`.

**Fisher's identity** says that the observed-data score is the conditional expectation of the
complete-data score given the observed data:

  `∇ log L(θ) = E_{k_θ}[S(θ, ·)]`,

with `L(θ) = ∫ f θ dρ` and `k_θ` the conditional law of the missing part (Louis, 1982; see
Little–Rubin, Section 8.4; differentiating it once more gives Louis's formula, their (8.26)–(8.27),
p. 198). It holds when the gradients of `f · z` are dominated near `θ` by a `ρ`-integrable
function, so that `L` can be differentiated under the integral sign, and `f θ` is almost
everywhere positive.

The gradient of the totalized EM criterion `Q(· | θ')` at `θ` is likewise the integral of
`S(θ, ·)` under the totalized measure `k_θ' = missingLaw ρ f θ'`, when the complete-data scores
are dominated under `k_θ'`. This integral is the conditional expectation `E_{k_θ'}[S(θ, ·)]` under
the side conditions documented on `missingLaw` and `emQ`: `f θ'` is a density slice (almost
everywhere nonnegative and integrable with `0 < L(θ')`) and `0 < f θ` almost everywhere under
`k_θ'`. At `θ' = θ`, under the positivity hypothesis of Fisher's identity, the two gradients
coincide, which is Fisher's identity in the form `∇ log L(θ) = ∇₁Q(θ | θ)`. It discharges the
hypothesis of the stationarity of EM
(`MeasureTheory.Measure.IsEMStep.hasGradientAt_obsLogLikelihood_zero`): an interior fixed point
of EM is a stationary point of the observed-data log-likelihood.

## Main definitions

* `TauCeti.completeScore f θ z`: the complete-data score `∇_θ log f θ z`.

## Main results

* `TauCeti.completeScore_eq_inv_smul`: `S(θ, z) = (f θ z)⁻¹ ∇_θ f θ z` where `f θ z ≠ 0`.
* `MeasureTheory.Measure.hasGradientAt_obsLikelihood`: `∇L(θ) = ∫ ∇_θ f θ dρ` under domination.
* `MeasureTheory.Measure.hasGradientAt_obsLogLikelihood`: **Fisher's identity**,
  `∇ log L(θ) = E_{k_θ}[S(θ, ·)]`.
* `MeasureTheory.Measure.hasGradientAt_emQ`: `∇₁Q(θ | θ') = ∫ S(θ, ·) dk_θ'` under domination.
* `MeasureTheory.Measure.IsEMStep.hasGradientAt_obsLogLikelihood_zero_of_dominated`: the
  stationarity of EM at an interior fixed point, with Fisher's identity proved rather than
  assumed.

A closing example computes both sides of Fisher's identity on a two-point missing part.

## References

* R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 3rd ed., Wiley
  (2019), Section 8.4, pp. 193–199.
* T. A. Louis, *Finding the observed information matrix when using the EM algorithm*, J. Roy.
  Statist. Soc. Ser. B 44 (1982), 226–233.
-/

public section

noncomputable section

open MeasureTheory

open scoped Topology Gradient

namespace TauCeti

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → Z → ℝ} {θ : E} {z : Z}

/-- The **complete-data score** `S(θ, z) = ∇_θ log f θ z`: the gradient in the parameter of the
complete-data log-likelihood at the missing part `z`. It is the junk value `0` where
`θ ↦ log f θ z` is not differentiable. For a real parameter the gradient is the derivative
(`gradient_eq_deriv'`), and this is the score `TauCeti.likelihoodScore` of a real-parameter
likelihood. -/
def completeScore (f : E → Z → ℝ) (θ : E) (z : Z) : E :=
  ∇ (fun θ' ↦ Real.log (f θ' z)) θ

theorem completeScore_def (f : E → Z → ℝ) (θ : E) (z : Z) :
    completeScore f θ z = ∇ (fun θ' ↦ Real.log (f θ' z)) θ := (rfl)

/-- Where the complete-data density is nonzero and has gradient `g` in the parameter, the
complete-data score is `(f θ z)⁻¹ • g`. -/
theorem completeScore_eq_inv_smul {g : E} (hf : HasGradientAt (f · z) g θ) (h0 : f θ z ≠ 0) :
    completeScore f θ z = (f θ z)⁻¹ • g :=
  ((Real.hasDerivAt_log h0).comp_hasGradientAt (g := (f · z)) hf).gradient

/-- Where the complete-data density is nonzero and has gradient `g` in the parameter, the density
times the complete-data score is that gradient: `f θ z • S(θ, z) = g`. -/
theorem smul_completeScore {g : E} (hf : HasGradientAt (f · z) g θ) (h0 : f θ z ≠ 0) :
    f θ z • completeScore f θ z = g := by
  rw [completeScore_eq_inv_smul hf h0, smul_inv_smul₀ h0]

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Z] {ρ : Measure Z} {f : E → Z → ℝ} {f' : E → Z → E} {θ θ' : E} {s : Set E}
  {G : Z → ℝ}

/-- The gradient of the observed-data likelihood `L(θ) = ∫ f θ dρ` is the integral of the
gradients of the complete-data density, `∇L(θ) = ∫ ∇_θ f θ z dρ(z)`, when the slices `f θ'` near
`θ` are almost everywhere strongly measurable, `f θ` is integrable, and for almost every `z` the
gradients `f' θ' z` of `f · z` at the points `θ'` of a neighbourhood `s` of `θ` are dominated by a
`ρ`-integrable `G z`. -/
theorem hasGradientAt_obsLikelihood (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (f θ') ρ) (hf_int : Integrable (f θ) ρ)
    (hf'_meas : AEStronglyMeasurable (f' θ) ρ) (hG : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, ‖f' θ' z‖ ≤ G z)
    (hG_int : Integrable G ρ) (hf' : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, HasGradientAt (f · z) (f' θ' z) θ') :
    HasGradientAt (ρ.obsLikelihood f) (∫ z, f' θ z ∂ρ) θ := by
  rw [funext obsLikelihood_def]
  exact hasGradientAt_integral_of_dominated_of_gradient_le hs hf_meas hf_int hf'_meas hG hG_int
    hf'

/-- **Fisher's identity** (Louis, 1982; Little–Rubin, Section 8.4): the observed-data score is
the conditional expectation of the complete-data score given the observed data,
`∇ log L(θ) = E_{k_θ}[S(θ, ·)]` with `k_θ = missingLaw ρ f θ`. The conditions are those of
`hasGradientAt_obsLikelihood`, under which `L` is differentiated under the integral sign, and the
almost everywhere positivity of `f θ`, under which the observed-data likelihood is positive
(unless `ρ = 0`, when both sides vanish) and `f θ • S(θ, ·) = ∇_θ f θ`. -/
theorem hasGradientAt_obsLogLikelihood (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (f θ') ρ) (hf_int : Integrable (f θ) ρ)
    (hpos : ∀ᵐ z ∂ρ, 0 < f θ z) (hf'_meas : AEStronglyMeasurable (f' θ) ρ)
    (hG : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, ‖f' θ' z‖ ≤ G z) (hG_int : Integrable G ρ)
    (hf' : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, HasGradientAt (f · z) (f' θ' z) θ') :
    HasGradientAt (ρ.obsLogLikelihood f) (∫ z, completeScore f θ z ∂ρ.missingLaw f θ) θ := by
  rcases eq_zero_or_neZero ρ with rfl | _
  · rw [funext (obsLogLikelihood_zero_measure f)]
    simpa using hasGradientAt_const θ (0 : ℝ)
  rw [funext obsLogLikelihood_def, ← Function.comp_def]
  convert (Real.hasDerivAt_log (obsLikelihood_pos hf_int hpos).ne').comp_hasGradientAt
    (hasGradientAt_obsLikelihood hs hf_meas hf_int hf'_meas hG hG_int hf') using 1
  rw [integral_missingLaw (hpos.mono fun _ hz ↦ hz.le)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hpos, hf'] with z hz hz'
  exact smul_completeScore (hz' θ (mem_of_mem_nhds hs)) hz.ne'

/-- The gradient of the totalized EM criterion in its first argument is the integral of the
complete-data score under the totalized measure `k_θ' = missingLaw ρ f θ'`:
`∇₁Q(θ | θ') = ∫ S(θ, z) dk_θ'(z)`, when the complete-data log-likelihoods `log f θ''` for `θ''`
near `θ` are almost everywhere strongly measurable under `k_θ'`, `log f θ` is `k_θ'`-integrable,
and for `k_θ'`-almost every `z` the log-likelihood `log f · z` is differentiable at the points
`θ''` of a neighbourhood `s` of `θ`, with scores `S(θ'', z)` dominated by a `k_θ'`-integrable
`H z`. The integral is the conditional expectation `E_{k_θ'}[S(θ, ·)]` of the complete-data score
given the observed data under the side conditions documented on `missingLaw` and `emQ`: `f θ'`
is a density slice (almost everywhere nonnegative and integrable with `0 < L(θ')`) and
`0 < f θ` almost everywhere under `k_θ'`. -/
theorem hasGradientAt_emQ {H : Z → ℝ} (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ θ'' in 𝓝 θ,
      AEStronglyMeasurable (fun z ↦ Real.log (f θ'' z)) (ρ.missingLaw f θ'))
    (hf_int : Integrable (fun z ↦ Real.log (f θ z)) (ρ.missingLaw f θ'))
    (hS_meas : AEStronglyMeasurable (completeScore f θ) (ρ.missingLaw f θ'))
    (hH : ∀ᵐ z ∂ρ.missingLaw f θ', ∀ θ'' ∈ s, ‖completeScore f θ'' z‖ ≤ H z)
    (hH_int : Integrable H (ρ.missingLaw f θ'))
    (hdiff : ∀ᵐ z ∂ρ.missingLaw f θ', ∀ θ'' ∈ s,
      DifferentiableAt ℝ (fun θ ↦ Real.log (f θ z)) θ'') :
    HasGradientAt (fun θ'' ↦ ρ.emQ f θ'' θ') (∫ z, completeScore f θ z ∂ρ.missingLaw f θ') θ := by
  simp_rw [emQ_def]
  exact hasGradientAt_integral_of_dominated_of_gradient_le hs hf_meas hf_int hS_meas hH hH_int
    (hdiff.mono fun _ hz θ'' hθ'' ↦ (hz θ'' hθ'').hasGradientAt)

/-- **Stationarity of EM** (Little–Rubin, Theorem 8.2, p. 195, by the same argument), with
Fisher's identity proved: at an interior fixed point `θ` of EM, the observed-data log-likelihood
has gradient `0`. The conditions are those of Fisher's identity `hasGradientAt_obsLogLikelihood`
at `θ`, and the integrability, domination and differentiability conditions of
`hasGradientAt_emQ` under the conditional law `k_θ` (its measurability conditions follow from
those of Fisher's identity, since `k_θ ≪ ρ`), which make `∇ log L(θ)` and `∇₁Q(θ | θ)` both equal
to `E_{k_θ}[S(θ, ·)]`. -/
theorem IsEMStep.hasGradientAt_obsLogLikelihood_zero_of_dominated {Θ : Set E} {H : Z → ℝ}
    (h : ρ.IsEMStep Θ f θ θ) (hΘ : Θ ∈ 𝓝 θ) (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (f θ') ρ) (hf_int : Integrable (f θ) ρ)
    (hpos : ∀ᵐ z ∂ρ, 0 < f θ z) (hf'_meas : AEStronglyMeasurable (f' θ) ρ)
    (hG : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, ‖f' θ' z‖ ≤ G z) (hG_int : Integrable G ρ)
    (hf' : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, HasGradientAt (f · z) (f' θ' z) θ')
    (hlog_int : Integrable (fun z ↦ Real.log (f θ z)) (ρ.missingLaw f θ))
    (hH : ∀ᵐ z ∂ρ.missingLaw f θ, ∀ θ' ∈ s, ‖completeScore f θ' z‖ ≤ H z)
    (hH_int : Integrable H (ρ.missingLaw f θ))
    (hdiff : ∀ᵐ z ∂ρ.missingLaw f θ, ∀ θ' ∈ s,
      DifferentiableAt ℝ (fun θ ↦ Real.log (f θ z)) θ') :
    HasGradientAt (ρ.obsLogLikelihood f) 0 θ := by
  have hac := missingLaw_absolutelyContinuous (ρ := ρ) (f := f) θ
  have hlog_meas : ∀ᶠ θ' in 𝓝 θ,
      AEStronglyMeasurable (fun z ↦ Real.log (f θ' z)) (ρ.missingLaw f θ) :=
    hf_meas.mono fun _ h ↦ h.aemeasurable.log.aestronglyMeasurable.mono_ac hac
  have hS_meas : AEStronglyMeasurable (completeScore f θ) (ρ.missingLaw f θ) := by
    refine (AEStronglyMeasurable.congr (f := fun z ↦ (f θ z)⁻¹ • f' θ z)
      (hf_int.aemeasurable.inv.aestronglyMeasurable.smul hf'_meas) ?_).mono_ac hac
    filter_upwards [hpos, hf'] with z hz hz'
    exact (completeScore_eq_inv_smul (hz' θ (mem_of_mem_nhds hs)) hz.ne').symm
  exact h.hasGradientAt_obsLogLikelihood_zero hΘ
    (hasGradientAt_emQ hs hlog_meas hlog_int hS_meas hH hH_int hdiff)
    (hasGradientAt_obsLogLikelihood hs hf_meas hf_int hpos hf'_meas hG hG_int hf')

/-! ### Example: a two-point missing part

The missing part is `z : Bool` under counting measure, with complete-data density `θ` at `true`
and `1` at `false`, for `θ > 0`. Then `L(θ) = θ + 1`, so `∇ log L(θ) = (θ + 1)⁻¹`. The
complete-data score is `θ⁻¹` at `true` and `0` at `false`, and the conditional law gives `true`
the probability `θ / (θ + 1)`, so `E_{k_θ}[S(θ, ·)] = (θ + 1)⁻¹` as well. -/

example {θ : ℝ} (hθ : 0 < θ) :
    HasGradientAt ((count : Measure Bool).obsLogLikelihood fun θ b ↦ if b then θ else 1)
      (θ + 1)⁻¹ θ := by
  set f : ℝ → Bool → ℝ := fun θ b ↦ if b then θ else 1
  have hf' (θ' : ℝ) (b : Bool) : HasGradientAt (f · b) (if b then 1 else 0) θ' := by
    cases b <;> simp only [f, Bool.false_eq_true, ↓reduceIte]
    · exact hasGradientAt_const θ' (1 : ℝ)
    · have h := (hasDerivAt_id θ').hasGradientAt
      simp only [map_one] at h
      exact h
  have h := hasGradientAt_obsLogLikelihood (ρ := count) (f := f) (G := fun _ ↦ 1)
    (Ioi_mem_nhds hθ) (.of_forall fun _ ↦ .of_discrete) (.of_finite)
    (.of_forall fun b ↦ by cases b <;> simp [f, hθ]) .of_discrete
    (.of_forall fun b _ _ ↦ by cases b <;> simp) (integrable_const _)
    (.of_forall fun b θ' _ ↦ hf' θ' b)
  convert h using 1
  rw [integral_missingLaw (.of_forall fun b ↦ by cases b <;> simp [f, hθ.le]), obsLikelihood_def,
    integral_fintype .of_finite, integral_fintype .of_finite]
  simp [f, completeScore_eq_inv_smul (hf' θ true) (by simp [f, hθ.ne']),
    completeScore_eq_inv_smul (hf' θ false) (by simp [f]), hθ.ne']

end MeasureTheory.Measure
