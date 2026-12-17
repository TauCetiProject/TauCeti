/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.Statistics.Experiments.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Lebesgue.DiagonalSlices

/-!
# Location laws and likelihoods

`TauCeti.locationLaw η θ` has density `η (· - θ)` for nonnegative measurable `η`.
If `η` has integral one, each translate is a probability measure. The second moment of
the location score is the same Fisher integral at every location.

For a density `f` on `ℝ`, the location family has the densities `f (· - θ)`, and a sample
`x : ι → ℝ` indexed by a finite type has the likelihood `L(x, u) = ∏ i, f (x i - u)` at the
location `u`. This file describes the translated laws and the likelihood identities used in
location-equivariant estimation. For measurable `f` the likelihood is jointly measurable in
the sample and the location. Shifting the sample by `a` shifts the likelihood by `a` and changes
the first-moment integrand `u * L(x, u)` correspondingly. Changing `f` on a null set changes the
likelihood only on a Lebesgue-null set of locations, and the likelihood is almost everywhere
nonnegative when `f` is. For a density `f` of `P`, the lower integral of any loss
against the i.i.d. law `Pⁿ` decomposes along the diagonal lines `u ↦ z - u·1`, as the integral of
the likelihood-weighted loss on each line.

## Main results

* `TauCeti.locationLaw_apply` and `AEMeasurable.lintegral_locationLaw` evaluate sets and
  lower integrals under `TauCeti.locationLaw`.
* `TauCeti.map_add_right_locationLaw` identifies the translate by `t` with the law at `θ + t`.
* `TauCeti.measurePreserving_sub_left_locationLaw`: for an even density, the reflection
  `x ↦ 2 * θ - x` preserves the law at `θ`.
* `Filter.EventuallyLE.isProbabilityMeasure_locationLaw` gives a probability measure at
  every location for an a.e. nonnegative density of integral one.
* `AEMeasurable.toReal_rnDeriv_locationLaw` recovers the translated density a.e., and
  `AEMeasurable.integral_sq_locationScore` identifies the score's second moment with the
  Fisher integral.
* `TauCeti.measurable_prod_apply_sub`: for measurable `f`, `(x, u) ↦ ∏ i, f (x i - u)` is
  measurable.
* `TauCeti.prod_apply_add_sub`, `TauCeti.mul_prod_apply_add_sub`: the likelihood and the
  first-moment integrand `u * L(x, u)` at a shifted sample, pointwise in `u`.
* `TauCeti.prod_apply_sub_ae_eq`, `TauCeti.prod_apply_sub_ae_nonneg`: the likelihood of a.e.
  equal, resp. a.e. nonnegative, densities.
* `TauCeti.HasDensity.lintegral_pi_eq_lintegral_indicator_mul_lintegral_sub_const`: the lower
  integral of an a.e. measurable `ℝ≥0∞`-valued loss against `Pⁿ`, decomposed along the diagonal
  lines and weighted by the likelihood.

The joint measurability is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Inference/Families.lean`
(`measurable_prod_sub`, for samples indexed by `Fin n`); the other proofs are new.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

section

open MeasureTheory.Measure

variable {η : ℝ → ℝ}

/-- The location law with density `η (x - θ)` with respect to Lebesgue measure.
Negative values of the supplied function are clipped to zero. -/
noncomputable def locationLaw (η : ℝ → ℝ) (θ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (η (x - θ))

/-- The location law as a measure weighted by the translated density. -/
theorem locationLaw_def (η : ℝ → ℝ) (θ : ℝ) :
    locationLaw η θ = volume.withDensity fun x ↦ ENNReal.ofReal (η (x - θ)) := (rfl)

/-- The mass of a set under the location law is the lower integral of the translated
density over that set. -/
theorem locationLaw_apply (η : ℝ → ℝ) (θ : ℝ) (s : Set ℝ) :
    locationLaw η θ s = ∫⁻ x in s, ENNReal.ofReal (η (x - θ)) := by
  rw [locationLaw_def, withDensity_apply']

/-- Integration against the location law weights the integrand by the translated density.
The integrand need not be measurable. -/
theorem _root_.AEMeasurable.lintegral_locationLaw (hm : AEMeasurable η volume)
    (θ : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂locationLaw η θ = ∫⁻ x, ENNReal.ofReal (η (x - θ)) * g x := by
  have hθ := (measurePreserving_sub_right volume θ).quasiMeasurePreserving
  rw [locationLaw_def]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume
    (hm.comp_quasiMeasurePreserving hθ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g

/-- At location zero the law has the original density. -/
theorem locationLaw_zero (η : ℝ → ℝ) :
    locationLaw η 0 = volume.withDensity fun x ↦ ENNReal.ofReal (η x) := by
  simp [locationLaw_def]

/-- Translating the observations adds the shift to the location parameter. -/
@[simp]
theorem map_add_right_locationLaw (η : ℝ → ℝ) (θ t : ℝ) :
    (locationLaw η θ).map (· + t) = locationLaw η (θ + t) := by
  simp only [locationLaw_def, map_add_right_withDensity, sub_sub, add_comm t θ]

/-- If the density `η` is symmetric about `0`, the reflection `x ↦ 2 * θ - x` about `θ` preserves
the location law at `θ`.

Adapted from B. Braams, `lean-CKSD`, `CKSD/Asymptotics/Semiparametric.lean`
(`measurePreserving_reflect_locationLaw`). -/
theorem measurePreserving_sub_left_locationLaw (hsymm : ∀ᵐ x, η (-x) = η x) (θ : ℝ) :
    MeasurePreserving (2 * θ - ·) (locationLaw η θ) (locationLaw η θ) := by
  have hρ : MeasurePreserving (fun x : ℝ ↦ 2 * θ - x) volume volume :=
    measurePreserving_sub_left volume (2 * θ)
  have hsub := (measurePreserving_sub_right volume θ).quasiMeasurePreserving
  refine ⟨hρ.measurable, ext fun s hs ↦ ?_⟩
  rw [map_apply hρ.measurable hs, locationLaw_apply, locationLaw_apply,
    ← hρ.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft (2 * θ)).measurableEmbedding
      (fun x ↦ ENNReal.ofReal (η (x - θ))) s]
  refine lintegral_congr_ae (ae_restrict_of_ae ((hsub.ae hsymm).mono fun x hx ↦ ?_))
  simp only [show 2 * θ - x - θ = -(x - θ) by ring, hx]

/-- Every translate of a probability density gives a probability measure. -/
theorem _root_.Filter.EventuallyLE.isProbabilityMeasure_locationLaw
    (hη : 0 ≤ᵐ[volume] η) (h₁ : ∫ x, η x = 1) (θ : ℝ) :
    IsProbabilityMeasure (locationLaw η θ) := by
  have : IsProbabilityMeasure (locationLaw η 0) := by
    rw [locationLaw_zero]
    exact MeasureTheory.isProbabilityMeasure_withDensity_ofReal hη h₁
  rw [← zero_add θ, ← map_add_right_locationLaw]
  infer_instance

/-- Lebesgue measure dominates every location in the family. -/
theorem locationLaw_absolutelyContinuous (η : ℝ → ℝ) (θ : ℝ) : locationLaw η θ ≪ volume := by
  rw [locationLaw_def]
  exact withDensity_absolutelyContinuous _ _

/-- The real Radon–Nikodym derivative of the location law recovers the translated density. -/
theorem _root_.AEMeasurable.toReal_rnDeriv_locationLaw
    (hm : AEMeasurable η volume) (hη : 0 ≤ᵐ[volume] η) (θ : ℝ) :
    (fun x ↦ ((locationLaw η θ).rnDeriv volume x).toReal) =ᵐ[volume] fun x ↦ η (x - θ) := by
  have hθ := (measurePreserving_sub_right volume θ).quasiMeasurePreserving
  rw [locationLaw_def]
  filter_upwards [rnDeriv_withDensity₀ volume (hm.comp_quasiMeasurePreserving hθ).ennreal_ofReal,
    hθ.ae hη] with x hx hx₀
  simp only [Function.comp_apply] at hx
  rw [hx, ENNReal.toReal_ofReal hx₀]

/-- The second moment of the location score equals the Fisher integral, independently
of the location. Both sides use the Bochner integral convention for nonintegrable functions. -/
theorem _root_.AEMeasurable.integral_sq_locationScore (hm : AEMeasurable η volume)
    (hη : 0 ≤ᵐ[volume] η) (η' : ℝ → ℝ) (θ : ℝ) :
    ∫ x, (-(η' (x - θ) / η (x - θ))) ^ 2 ∂locationLaw η θ = ∫ x, η' x ^ 2 / η x := by
  have hθ := (measurePreserving_sub_right volume θ).quasiMeasurePreserving
  have hm' : AEMeasurable (fun x ↦ η (x - θ)) volume := hm.comp_quasiMeasurePreserving hθ
  rw [locationLaw_def, MeasureTheory.integral_withDensity_ofReal hm' (hθ.ae hη),
    ← integral_sub_right_eq_self (fun x ↦ η' x ^ 2 / η x) θ]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, neg_sq, div_pow]
  by_cases hx : η (x - θ) = 0
  · simp [hx]
  field_simp

end

variable {ι : Type*} [Fintype ι] {f : ℝ → ℝ}

/-- The location likelihood `(x, u) ↦ ∏ i, f (x i - u)` of a measurable `f` is jointly
measurable. -/
@[fun_prop]
theorem measurable_prod_apply_sub (hf : Measurable f) :
    Measurable fun p : (ι → ℝ) × ℝ ↦ ∏ i, f (p.1 i - p.2) :=
  Finset.measurable_prod _ fun i _ ↦
    hf.comp (((measurable_pi_apply i).comp measurable_fst).sub measurable_snd)

/-- The likelihood of the sample shifted by `a`, at the location `u`, is the likelihood of the
sample at `u - a`. -/
theorem prod_apply_add_sub (x : ι → ℝ) (a u : ℝ) :
    ∏ i, f (x i + a - u) = ∏ i, f (x i - (u - a)) :=
  Finset.prod_congr rfl fun i _ ↦ by rw [sub_sub_eq_add_sub]

/-- The first-moment integrand `u * L(x + a·1, u)` of the likelihood of the sample shifted by `a`,
at the location `u`: pointwise, it is the first-moment integrand of the likelihood of the sample
at `u - a` plus `a` times that likelihood. -/
theorem mul_prod_apply_add_sub (x : ι → ℝ) (a u : ℝ) :
    u * ∏ i, f (x i + a - u) =
      (u - a) * ∏ i, f (x i - (u - a)) + a * ∏ i, f (x i - (u - a)) := by
  rw [prod_apply_add_sub]
  ring

/-- Densities that agree Lebesgue-a.e. give likelihoods that agree at Lebesgue-a.e. location. -/
theorem prod_apply_sub_ae_eq {g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ι → ℝ) :
    (fun u ↦ ∏ i, f (x i - u)) =ᵐ[volume] fun u ↦ ∏ i, g (x i - u) := by
  filter_upwards [ae_all_iff.2 fun i ↦ (quasiMeasurePreserving_sub_left volume (x i)).ae hfg]
    with u hu using Finset.prod_congr rfl fun i _ ↦ hu i

/-- The likelihood of a Lebesgue-a.e. nonnegative density is nonnegative at Lebesgue-a.e.
location. -/
theorem prod_apply_sub_ae_nonneg (hf0 : 0 ≤ᵐ[volume] f) (x : ι → ℝ) :
    0 ≤ᵐ[volume] fun u ↦ ∏ i, f (x i - u) := by
  filter_upwards [ae_all_iff.2 fun i ↦ (quasiMeasurePreserving_sub_left volume (x i)).ae hf0]
    with u hu using Finset.prod_nonneg fun i _ ↦ hu i

/-- **The i.i.d. law of a density, sliced along the diagonal lines.** For a density `f` of `P` and
an a.e. measurable loss `L : (ι → ℝ) → ℝ≥0∞`, the lower integral of `L` against `Pⁿ` is the
integral, against the indicator of `z i₀ ∈ [0, 1]`, of the likelihood-weighted integrals
`∫⁻ u, ofReal (∏ i, f (z i - u)) * L (z - u·1)` along the lines `u ↦ z - u·1`. -/
theorem HasDensity.lintegral_pi_eq_lintegral_indicator_mul_lintegral_sub_const {P : Measure ℝ}
    (hf : HasDensity P volume f) (i₀ : ι) {L : (ι → ℝ) → ℝ≥0∞}
    (hL : AEMeasurable L (Measure.pi fun _ : ι ↦ P)) :
    ∫⁻ x, L x ∂(Measure.pi fun _ : ι ↦ P) =
      ∫⁻ z : ι → ℝ, (Icc (0 : ℝ) 1).indicator 1 (z i₀) *
        ∫⁻ u : ℝ, ENNReal.ofReal (∏ i, f (z i - u)) * L fun i ↦ z i - u := by
  have hprod := HasDensity.pi fun _ : ι ↦ hf
  rw [hprod.eq_withDensity] at hL ⊢
  exact lintegral_withDensity_eq_lintegral_indicator_mul_lintegral_sub_const i₀
    hprod.measurable.ennreal_ofReal.aemeasurable hL

end TauCeti
