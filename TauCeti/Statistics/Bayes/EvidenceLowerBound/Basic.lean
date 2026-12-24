/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.ImportanceSampling.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.Probability.HasLaw
import TauCeti.Probability.ProductMeasure

/-!
# The evidence lower bound

In a latent-variable model, fix an observation. The model is then a finite measure `p` on the
latent space `Z` (in the usual setting `p(dz) = p(x, z) dz`, the joint density at the observation
`x` against a reference measure). Its total mass `p(Z)` is the *evidence* of the observation and,
when the evidence is positive, the normalized measure `(p Z)⁻¹ • p` is the *posterior*.
Variational inference replaces the log-evidence `log p(Z)`, which can rarely be computed, by the
*evidence lower bound*

  `elbo p r = ∫ log (dp/dr) dr`

of a probability measure `r` on `Z`. When `log (dp/dr)` is integrable under `r`, this is an
expectation under `r` that can be estimated by sampling from `r`. With the importance weight
`w = dp/dq` of a proposal `q` (`TauCeti.isWeight`), the *importance-weighted bound* `L_k`
(`MeasureTheory.Measure.iwElbo`) is the integral of the logarithm of the average of `w` over the
first `k` coordinates against the product `Measure.infinitePi fun _ ↦ q`. When `q` is a
probability measure, these coordinates are independent samples of `q` and the first bound `L_1` is
the evidence lower bound of `q`; otherwise the product measure is `0` and so is every `L_k`.

The main result is the *evidence lower bound identity*: for a finite `p` and a probability
measure `r ≪ p` with `log (dp/dr)` integrable under `r`, the evidence is positive, the relative
entropy of `r` from the posterior is finite (`TauCeti.klDiv_inv_smul_ne_top`) and

  `elbo p r + KL(r ‖ (p Z)⁻¹ • p) = log p(Z)`.

So the evidence lower bound lies below the log-evidence, with equality exactly when `r` is the
posterior. The proposal `r` may vanish where `p` does not.

Against a reference probability measure `μ`, such as the prior, the bound splits as
`elbo p r = ∫ log (dp/dμ) dr - KL(r ‖ μ)`, an expected log-likelihood minus a relative entropy.
The same change of reference shows that `log (dp/dr)` is integrable under any `r ≪ p` that is
dominated by a multiple of a finite measure `μ` under which `log (dp/dμ)` is integrable, so the
identity applies to such `r`.

## Main definitions

* `MeasureTheory.Measure.elbo p r`: the evidence lower bound `∫ log (dp/dr) dr`.
* `MeasureTheory.Measure.iwElbo p q k`: the importance-weighted bound
  `E log ((1/k) ∑_{i<k} w(zᵢ))`, with `z₀, z₁, …` the coordinates of
  `Measure.infinitePi fun _ ↦ q`.

## Main results

* `MeasureTheory.Measure.iwElbo_one`: for a probability measure `q`, `L_1` is the evidence lower
  bound of the proposal.
* `MeasureTheory.Measure.elbo_add_toReal_klDiv_eq_log`: the evidence lower bound identity.
* `MeasureTheory.Measure.elbo_le_log`: the evidence lower bound lies below the log-evidence.
* `MeasureTheory.Measure.elbo_eq_log_iff`: equality holds exactly at the posterior.
* `MeasureTheory.Measure.elbo_eq_integral_log_isWeight_sub_toReal_klDiv`: the evidence lower
  bound as an expected log-likelihood minus a relative entropy.
* `MeasureTheory.Measure.integrable_log_isWeight_of_le_smul`: integrability of `log (dp/dr)` for a
  dominated proposal `r`.

## Implementation notes

The weight is read in `ℝ`, with `Real.log 0 = 0`, and a non-integrable function has Bochner
integral `0`. So the statements assume `r ≪ p` (which makes `dp/dr` positive `r`-almost
everywhere) and the integrability of `log (dp/dr)` under `r`; without `r ≪ p`, for `p = δ₀` and
`r = δ₁` on `{0, 1}` the bound `elbo p r` is the junk value `Real.log 0 = 0 = log p(Z)` although
`r` is not the posterior.

## References

* Diederik P. Kingma and Max Welling, *Auto-encoding variational Bayes*, ICLR 2014;
  arXiv:1312.6114, §2.2 and eqs. (1)–(3), p. 3.
* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, eq. (8), p. 3.
-/

public section

open MeasureTheory InformationTheory Finset TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {Z : Type*} {mZ : MeasurableSpace Z}

/-- The evidence lower bound `∫ log (dp/dr) dr` of a measure `r` on the latent space, for the
finite measure `p` that the model assigns to the latent variable at a fixed observation. For a
probability measure `r ≪ p` with integrable `log (dp/dr)` it equals
`log p(Z) - KL(r ‖ (p Z)⁻¹ • p)` (`MeasureTheory.Measure.elbo_add_toReal_klDiv_eq_log`). -/
noncomputable def elbo (p r : Measure Z) : ℝ :=
  ∫ z, Real.log (isWeight p r z) ∂r

theorem elbo_def (p r : Measure Z) : elbo p r = ∫ z, Real.log (isWeight p r z) ∂r := (rfl)

/-- The evidence lower bound is the integral of the log-likelihood ratio `llr p r` against `r`. -/
theorem elbo_eq_integral_llr (p r : Measure Z) : elbo p r = ∫ z, llr p r z ∂r := by
  rw [elbo_def, log_isWeight_eq_llr]

/-- The evidence lower bound of the zero measure is the junk value `0`. -/
@[simp]
theorem elbo_zero_right (p : Measure Z) : elbo p 0 = 0 := by
  simp [elbo_def]

/-- The evidence lower bound for the zero model is the junk value `log 0 = 0`. -/
@[simp]
theorem elbo_zero_left (r : Measure Z) : elbo 0 r = 0 := by
  rw [elbo_def, integral_eq_zero_of_ae]
  filter_upwards [rnDeriv_zero r] with z hz
  simp [isWeight_def, hz]

/-- The importance-weighted bound `L_k = E log ((1/k) ∑_{i<k} w(zᵢ))` of the proposal `q` for
the model `p`, with `w = dp/dq` the importance weight and `z₀, z₁, …` the coordinates of
`Measure.infinitePi fun _ ↦ q`. When `q` is a probability measure these are independent samples of
law `q`; otherwise the product measure is `0` and so is the bound. For `k = 0` the average of no
weights is `0` and so is the bound (`MeasureTheory.Measure.iwElbo_zero`). -/
noncomputable def iwElbo (p q : Measure Z) (k : ℕ) : ℝ :=
  ∫ ω, Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k ω)
    ∂Measure.infinitePi fun _ : ℕ ↦ q

theorem iwElbo_def (p q : Measure Z) (k : ℕ) :
    iwElbo p q k = ∫ ω, Real.log (isEstimator p q (fun _ ↦ 1) (fun i ω ↦ ω i) k ω)
      ∂Measure.infinitePi fun _ : ℕ ↦ q := (rfl)

/-- The importance-weighted bound with no samples is the junk value `log 0 = 0`. -/
@[simp]
theorem iwElbo_zero (p q : Measure Z) : iwElbo p q 0 = 0 := by
  simp [iwElbo_def]

/-- The importance-weighted bounds of a proposal `q` that is not a probability measure are `0`,
since the product measure `Measure.infinitePi fun _ ↦ q` is then `0`. -/
@[simp]
theorem iwElbo_of_not_isProbabilityMeasure {q : Measure Z} (hq : ¬ IsProbabilityMeasure q)
    (p : Measure Z) (k : ℕ) : iwElbo p q k = 0 := by
  rw [iwElbo_def,
    TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦ hq (h 0)]
  simp

/-- The importance-weighted bounds for the zero model are the junk value `log 0 = 0`. -/
@[simp]
theorem iwElbo_zero_left (q : Measure Z) (k : ℕ) : iwElbo 0 q k = 0 := by
  by_cases hq : IsProbabilityMeasure q
  · have h (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
    rw [iwElbo_def, integral_eq_zero_of_ae]
    filter_upwards [ae_all_iff.2 fun i ↦ (h i).ae (rnDeriv_zero q)] with ω hω
    simp [isEstimator_one, isWeight_def, hω]
  · exact iwElbo_of_not_isProbabilityMeasure hq 0 k

/-- For a probability measure `q`, the first importance-weighted bound is the evidence lower bound
of the proposal itself, since the first sample has law `q`. -/
@[simp]
theorem iwElbo_one (p q : Measure Z) [IsProbabilityMeasure q] : iwElbo p q 1 = elbo p q := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) 0).hasLaw.integral_comp
    (f := fun z ↦ Real.log (isWeight p q z)) (measurable_isWeight p q).log.aestronglyMeasurable
  simpa [iwElbo_def, elbo_def, isEstimator_one] using h

section Identity

variable {p r : Measure Z} [IsFiniteMeasure p]

/-- **The evidence lower bound identity.** For a finite measure `p` and a probability measure
`r ≪ p` with `log (dp/dr)` integrable under `r`, the evidence lower bound of `r` plus the relative
entropy of `r` from the posterior `(p Z)⁻¹ • p` is the log-evidence `log p(Z)`. The evidence is
positive since `r ≠ 0`, and the relative entropy is finite (`TauCeti.klDiv_inv_smul_ne_top`), so
no information is lost in reading it in `ℝ`. -/
theorem elbo_add_toReal_klDiv_eq_log [IsProbabilityMeasure r] (hrp : r ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p r z)) r) :
    elbo p r + (klDiv r ((p Set.univ)⁻¹ • p)).toReal = Real.log (p.real Set.univ) := by
  have : NeZero p := ⟨measure_univ_pos.1 (hrp.pos_mono (measure_univ_pos.2 (NeZero.ne r)))⟩
  -- Read the relative entropy as the integral of the log-likelihood ratio, then split it.
  rw [toReal_klDiv_of_measure_eq (hrp.smul_right (ENNReal.inv_ne_zero.2 (measure_ne_top p _)))
      (by rw [measure_univ, measure_univ]),
    integral_congr_ae (llr_inv_smul_ae_eq hrp),
    integral_sub (integrable_const _) (log_isWeight_eq_llr p r ▸ hlog)]
  simp [elbo_eq_integral_llr]

/-- **The evidence lower bound.** For a finite measure `p` and a probability measure `r ≪ p` with
`log (dp/dr)` integrable under `r`, the evidence lower bound of `r` lies below the log-evidence. -/
theorem elbo_le_log [IsProbabilityMeasure r] (hrp : r ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p r z)) r) :
    elbo p r ≤ Real.log (p.real Set.univ) := by
  rw [← elbo_add_toReal_klDiv_eq_log hrp hlog]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- For a finite measure `p` and a probability measure `r ≪ p` with `log (dp/dr)` integrable
under `r`, the evidence lower bound of `r` equals the log-evidence exactly when `r` is the
posterior `(p Z)⁻¹ • p`. -/
theorem elbo_eq_log_iff [IsProbabilityMeasure r] (hrp : r ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p r z)) r) :
    elbo p r = Real.log (p.real Set.univ) ↔ r = (p Set.univ)⁻¹ • p := by
  rw [← elbo_add_toReal_klDiv_eq_log hrp hlog, left_eq_add, ENNReal.toReal_eq_zero_iff,
    or_iff_left (klDiv_inv_smul_ne_top hrp (log_isWeight_eq_llr p r ▸ hlog)), klDiv_eq_zero_iff]

end Identity

section Reference

variable {p μ r : Measure Z}

/-- Let `r ≪ p` have finite relative entropy from a reference measure `μ`. Then the logarithm
`log (dp/dr)` of the weight of `p` against `r` is `r`-integrable exactly when the logarithm
`log (dp/dμ)` of the weight of `p` against `μ` is. Neither `p ≪ μ` nor `μ ≪ p` is needed. -/
theorem integrable_log_isWeight_iff_of_klDiv_ne_top [SigmaFinite p] [SigmaFinite μ]
    [SigmaFinite r] (hrp : r ≪ p) (hkl : klDiv r μ ≠ ∞) :
    Integrable (fun z ↦ Real.log (isWeight p r z)) r ↔
      Integrable (fun z ↦ Real.log (isWeight p μ z)) r := by
  obtain ⟨hrμ, hint⟩ := klDiv_ne_top_iff.1 hkl
  rw [log_isWeight_eq_llr, log_isWeight_eq_llr, integrable_congr (llr_ae_eq_llr_sub_llr hrp hrμ)]
  exact ⟨fun h ↦ by simpa using h.add hint, fun h ↦ h.sub hint⟩

/-- **The evidence lower bound as an expected log-likelihood minus a relative entropy.** Let `μ`
and `r` be probability measures with `r ≪ p`, `klDiv r μ` finite and `log (dp/dμ)` integrable
under `r`. Then

  `elbo p r = ∫ log (dp/dμ) dr - KL(r ‖ μ)`.

When `μ` is the prior and `p` the joint measure at an observation, `dp/dμ` is the likelihood of
the observation, and this is the form of the bound fitted in variational autoencoders
(Kingma–Welling, eq. (3)). -/
theorem elbo_eq_integral_log_isWeight_sub_toReal_klDiv [SigmaFinite p] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure r] (hrp : r ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p μ z)) r) (hkl : klDiv r μ ≠ ∞) :
    elbo p r = ∫ z, Real.log (isWeight p μ z) ∂r - (klDiv r μ).toReal := by
  obtain ⟨hrμ, hint⟩ := klDiv_ne_top_iff.1 hkl
  rw [log_isWeight_eq_llr] at hlog ⊢
  rw [elbo_eq_integral_llr, integral_congr_ae (llr_ae_eq_llr_sub_llr hrp hrμ), Pi.sub_def,
    integral_sub hlog hint, toReal_klDiv_of_measure_eq hrμ (by simp)]

/-- **Integrability of the log-weight of a dominated proposal.** Let `μ` be a finite measure with
`log (dp/dμ)` integrable under `μ`, and let `r ≪ p` with `r ≤ c • μ`. Then `log (dp/dr)` is
integrable under `r`, so the evidence lower bound identity
(`MeasureTheory.Measure.elbo_add_toReal_klDiv_eq_log`) applies to `r`. -/
theorem integrable_log_isWeight_of_le_smul [SigmaFinite p] [IsFiniteMeasure μ] {c : ℝ≥0}
    (hrp : r ≪ p) (hr : r ≤ c • μ) (hlog : Integrable (fun z ↦ Real.log (isWeight p μ z)) μ) :
    Integrable (fun z ↦ Real.log (isWeight p r z)) r :=
  have : IsFiniteMeasure r := isFiniteMeasure_of_le (c • μ) hr
  (integrable_log_isWeight_iff_of_klDiv_ne_top hrp (klDiv_ne_top_of_le_smul hr)).2
    (hlog.smul_measure_nnreal.mono_measure hr)

end Reference

end MeasureTheory.Measure
