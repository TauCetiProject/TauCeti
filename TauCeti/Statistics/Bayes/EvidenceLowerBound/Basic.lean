/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.ImportanceSampling.Basic

/-!
# The evidence lower bound

In a latent-variable model, fix an observation. The model is then a finite measure `p` on the
latent space `Z` (in the usual setting `p(dz) = p(x, z) dz`, the joint density at the observation
`x` against a reference measure). Its total mass `p(Z)` is the *evidence* of the observation and
the normalized measure `(p Z)⁻¹ • p` is the *posterior*. Variational inference replaces the
log-evidence `log p(Z)`, which can rarely be computed, by the *evidence lower bound*

  `elbo p r = ∫ log (dp/dr) dr`

of a probability measure `r` on `Z`, an expectation under `r` that can be estimated by sampling
from `r`. With the importance weight `w = dp/dq` of a proposal `q` (`TauCeti.isWeight`), the
*importance-weighted bound* `L_k` (`MeasureTheory.Measure.iwElbo`) is the integral of the
logarithm of the average of `w` over the first `k` coordinates against the product
`Measure.infinitePi fun _ ↦ q`. When `q` is a probability measure, these coordinates are
independent samples of `q` and the first bound `L_1` is the evidence lower bound of `q`; otherwise
the product measure is `0` and so is every `L_k`.

The main result is the *evidence lower bound identity*: for a finite `p` and a probability
measure `r ≪ p` with `log (dp/dr)` integrable under `r`, the relative entropy of `r` from the
posterior is finite and

  `elbo p r + KL(r ‖ (p Z)⁻¹ • p) = log p(Z)`.

So the evidence lower bound lies below the log-evidence, with equality exactly when `r` is the
posterior. The proposal `r` may vanish where `p` does not.

## Main definitions

* `MeasureTheory.Measure.elbo p r`: the evidence lower bound `∫ log (dp/dr) dr`.
* `MeasureTheory.Measure.iwElbo p q k`: the importance-weighted bound
  `E log ((1/k) ∑_{i<k} w(zᵢ))`, with `z₀, z₁, …` the coordinates of
  `Measure.infinitePi fun _ ↦ q`.

## Main results

* `MeasureTheory.Measure.iwElbo_one`: for a probability measure `q`, `L_1` is the evidence lower
  bound of the proposal.
* `MeasureTheory.Measure.klDiv_inv_smul_ne_top`: the relative entropy of `r` from the posterior
  is finite.
* `MeasureTheory.Measure.elbo_add_toReal_klDiv_eq_log`: the evidence lower bound identity.
* `MeasureTheory.Measure.elbo_le_log`: the evidence lower bound lies below the log-evidence.
* `MeasureTheory.Measure.elbo_eq_log_iff`: equality holds exactly at the posterior.

## Implementation notes

The weight is read in `ℝ`, with `Real.log 0 = 0`, and a non-integrable function has Bochner
integral `0`. So the statements assume `r ≪ p` (which makes `dp/dr` positive `r`-almost
everywhere) and the integrability of `log (dp/dr)` under `r`; without `r ≪ p`, for `p = δ₀` and
`r = δ₁` on `{0, 1}` the bound `elbo p r` is the junk value `Real.log 0 = 0 = log p(Z)` although
`r` is not the posterior.

## References

* Diederik P. Kingma and Max Welling, *Auto-encoding variational Bayes*, ICLR 2014;
  arXiv:1312.6114, §2.2 and eqs. (1)–(2), p. 3.
* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, eq. (8), p. 3.
-/

public section

open MeasureTheory InformationTheory Finset TauCeti
open scoped ENNReal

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
  simp only [elbo_def, isWeight_def, llr_def]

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

/-- For a probability measure `q`, the first importance-weighted bound is the evidence lower bound
of the proposal itself, since the first sample has law `q`. -/
@[simp]
theorem iwElbo_one (p q : Measure Z) [IsProbabilityMeasure q] : iwElbo p q 1 = elbo p q := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) 0).hasLaw.integral_comp
    (f := fun z ↦ Real.log (isWeight p q z)) (measurable_isWeight p q).log.aestronglyMeasurable
  simpa [iwElbo_def, elbo_def, isEstimator_one] using h

section Identity

variable {p r : Measure Z} [IsFiniteMeasure p]

/-- For a finite `r ≪ p`, the log-likelihood ratio of `r` against the posterior `(p Z)⁻¹ • p` is
`log p(Z) - log (dp/dr)`, `r`-almost everywhere. -/
private theorem llr_inv_smul_ae_eq [IsFiniteMeasure r] (hrp : r ≪ p) :
    llr r ((p Set.univ)⁻¹ • p) =ᵐ[r]
      fun z ↦ Real.log (p.real Set.univ) - Real.log (isWeight p r z) := by
  rcases eq_zero_or_neZero r with rfl | _
  · simp [Filter.EventuallyEq]
  have hp : p Set.univ ≠ 0 := fun h ↦
    NeZero.ne r (absolutelyContinuous_zero_iff.1 (measure_univ_eq_zero.1 h ▸ hrp))
  filter_upwards [llr_smul_right hrp _ (ENNReal.inv_ne_zero.2 (measure_ne_top p _))
    (ENNReal.inv_ne_top.2 hp), neg_llr hrp] with z hz hneg
  rw [Pi.neg_apply] at hneg
  rw [hz, ← neg_neg (llr r p z), hneg, llr_def, isWeight_def,
    ENNReal.toReal_inv, Real.log_inv, measureReal_def]
  ring

/-- For a finite measure `r ≪ p` with `log (dp/dr)` integrable under `r`, the relative entropy of
`r` from the posterior `(p Z)⁻¹ • p` is finite. -/
theorem klDiv_inv_smul_ne_top [IsFiniteMeasure r] (hrp : r ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p r z)) r) :
    klDiv r ((p Set.univ)⁻¹ • p) ≠ ∞ :=
  klDiv_ne_top (hrp.smul_right (ENNReal.inv_ne_zero.2 (measure_ne_top p _)))
    ((integrable_congr (llr_inv_smul_ae_eq hrp)).2 ((integrable_const _).sub hlog))

/-- **The evidence lower bound identity.** For a finite measure `p` and a probability measure
`r ≪ p` with `log (dp/dr)` integrable under `r`, the evidence lower bound of `r` plus the relative
entropy of `r` from the posterior `(p Z)⁻¹ • p` is the log-evidence `log p(Z)`. The relative
entropy is finite (`MeasureTheory.Measure.klDiv_inv_smul_ne_top`), so no information is lost in
reading it in `ℝ`. -/
theorem elbo_add_toReal_klDiv_eq_log [IsProbabilityMeasure r] (hrp : r ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p r z)) r) :
    elbo p r + (klDiv r ((p Set.univ)⁻¹ • p)).toReal = Real.log (p.real Set.univ) := by
  have : NeZero p :=
    ⟨fun h ↦ IsProbabilityMeasure.ne_zero r (absolutelyContinuous_zero_iff.1 (h ▸ hrp))⟩
  rw [toReal_klDiv_of_measure_eq (hrp.smul_right (ENNReal.inv_ne_zero.2 (measure_ne_top p _)))
      (by rw [measure_univ, measure_univ]),
    integral_congr_ae (llr_inv_smul_ae_eq hrp), integral_sub (integrable_const _) hlog, elbo_def,
    integral_const, probReal_univ, one_smul, add_sub_cancel]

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
  have : NeZero p :=
    ⟨fun h ↦ IsProbabilityMeasure.ne_zero r (absolutelyContinuous_zero_iff.1 (h ▸ hrp))⟩
  rw [← elbo_add_toReal_klDiv_eq_log hrp hlog, left_eq_add,
    ENNReal.toReal_eq_zero_iff, or_iff_left (klDiv_inv_smul_ne_top hrp hlog), klDiv_eq_zero_iff]

end Identity

end MeasureTheory.Measure
