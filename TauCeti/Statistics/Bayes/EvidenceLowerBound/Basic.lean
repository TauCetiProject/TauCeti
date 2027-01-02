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
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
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
posterior. The proposal `r` may vanish where `p` does not. By Pinsker's inequality the gap
`log p(Z) - elbo p r` then controls how far expectations under `r` are from posterior
expectations: for `f` bounded in norm by `C`, they differ by at most
`C * √(2 * (log p(Z) - elbo p r))`.

## Main definitions

* `MeasureTheory.Measure.elbo p r`: the evidence lower bound `∫ log (dp/dr) dr`.
* `MeasureTheory.Measure.iwElbo p q k`: the importance-weighted bound
  `E log ((1/k) ∑_{i<k} w(zᵢ))`, with `z₀, z₁, …` the coordinates of
  `Measure.infinitePi fun _ ↦ q`.

## Main results

* `MeasureTheory.Measure.iwElbo_one`: for a probability measure `q`, `L_1` is the evidence lower
  bound of the proposal.
* `MeasureTheory.Measure.iwElbo_eq_integral_pi`,
  `MeasureTheory.Measure.iwElbo_add_one_eq_integral_prod`: for a probability measure `q`, `L_k`
  is an integral against the finite product `qᵏ`, and `L_(n+1)` one against `q ⊗ qⁿ`, which
  separates one sample from the `n` others; the integrands are integrable when `log (dp/dq)` is
  (`MeasureTheory.Integrable.log_inv_mul_sum_isWeight`,
  `MeasureTheory.Integrable.log_inv_mul_add_sum_isWeight`).
* `MeasureTheory.Measure.iwElbo_eq_log_of_isWeight_ae_eq`: a weight that is almost everywhere the
  constant `c` makes every bound `L_k` with `k ≥ 1` equal to `log c`.
* `MeasureTheory.Measure.iwElbo_smul_self`: for the model `c • q`, every bound `L_k` with `k ≥ 1`
  is `log c`; when `c ≠ 0, ∞`, the posterior of `c • q` is the proposal `q`.
* `MeasureTheory.Measure.elbo_add_toReal_klDiv_eq_log` and
  `MeasureTheory.Measure.klDiv_inv_smul_eq_ofReal_log_sub_elbo`: the evidence lower bound identity.
* `MeasureTheory.Measure.elbo_le_log`: the evidence lower bound lies below the log-evidence.
* `MeasureTheory.Measure.elbo_eq_log_iff`: equality holds exactly at the posterior.
* `MeasureTheory.Measure.elbo_inv_smul_self`: at the posterior the evidence lower bound is the
  log-evidence.
* `MeasureTheory.Measure.norm_integral_sub_integral_inv_smul_le_mul_sqrt_log_sub_elbo`: the gap
  `log p(Z) - elbo p r` bounds the error of expectations under `r` as approximations of posterior
  expectations.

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

/-- If the importance weight is `q`-almost everywhere the constant `c`, every importance-weighted
bound `L_k` with `k ≥ 1` is `log c`: almost surely the average of the first `k` weights is `c`. -/
theorem iwElbo_eq_log_of_isWeight_ae_eq {p q : Measure Z} [IsProbabilityMeasure q] {c : ℝ}
    (hw : isWeight p q =ᵐ[q] fun _ ↦ c) {k : ℕ} (hk : k ≠ 0) : iwElbo p q k = Real.log c := by
  have h (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).hasLaw
  rw [iwElbo_def]
  refine integral_eq_const ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (h i).ae hw] with ω hω
  rw [isEstimator_one, Finset.sum_congr rfl fun i _ ↦ hω i, sum_const, card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hk)]

/-- For a probability measure `q` and any `c`, the importance weight of the model `c • q` is
`q`-almost everywhere `c`, so every bound `L_k` with `k ≥ 1` is `log c`. When `c ≠ 0, ∞`, the
posterior of `c • q` is `q` (`ProbabilityTheory.cond_smul` with the event `Set.univ`); for `c = 0`
or `c = ∞` the weight is read in `ℝ` as `c.toReal = 0` and the value is the junk value
`log 0 = 0`. -/
theorem iwElbo_smul_self (q : Measure Z) [IsProbabilityMeasure q] (c : ℝ≥0∞) {k : ℕ}
    (hk : k ≠ 0) : iwElbo (c • q) q k = Real.log c.toReal := by
  have h := q.rnDeriv_withDensity (measurable_const (a := c))
  rw [withDensity_const] at h
  refine iwElbo_eq_log_of_isWeight_ae_eq ?_ hk
  filter_upwards [h] with z hz
  rw [isWeight_def, hz]

/-- The importance-weighted bounds for the zero model are the junk value `log 0 = 0`. -/
@[simp]
theorem iwElbo_zero_left (q : Measure Z) (k : ℕ) : iwElbo 0 q k = 0 := by
  by_cases hq : IsProbabilityMeasure q
  · rcases eq_or_ne k 0 with rfl | hk
    · exact iwElbo_zero 0 q
    · simpa using iwElbo_smul_self q 0 hk
  · exact iwElbo_of_not_isProbabilityMeasure hq 0 k

/-- For a probability measure `q`, the first importance-weighted bound is the evidence lower bound
of the proposal itself, since the first sample has law `q`. -/
@[simp]
theorem iwElbo_one (p q : Measure Z) [IsProbabilityMeasure q] : iwElbo p q 1 = elbo p q := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) 0).hasLaw.integral_comp
    (f := fun z ↦ Real.log (isWeight p q z)) (measurable_isWeight p q).log.aestronglyMeasurable
  simpa [iwElbo_def, elbo_def, isEstimator_one] using h

section FiniteSample

/-! ### The importance-weighted bounds as integrals over finitely many samples

The bound `L_k` reads only the first `k` coordinates of the infinite product, which have the law
`qᵏ = Measure.pi fun _ : Fin k ↦ q`. So `L_k` is an integral against `qᵏ`, and `L_(n+1)` an
integral against `q ⊗ qⁿ` that separates one sample from the `n` others, the form in which the
augmented proposal of importance-weighted variational inference is compared with `L_(n+1)`. -/

/-- **The importance-weighted bound over `k` samples.** For a probability measure `q`, the bound
`L_k` is the integral of the logarithm of the average of the weights `w = dp/dq` of `k` points
against the finite product `qᵏ`. -/
theorem iwElbo_eq_integral_pi (p q : Measure Z) [IsProbabilityMeasure q] (k : ℕ) :
    iwElbo p q k =
      ∫ y, Real.log ((k : ℝ)⁻¹ * ∑ i, isWeight p q (y i)) ∂Measure.pi fun _ : Fin k ↦ q := by
  -- The first `k` coordinates of the infinite product have law `qᵏ`.
  have hmp := Measure.infinitePi_eq_pi (μ := fun _ : Fin k ↦ q) ▸
    measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ ↦ q) Fin.val_injective
  rw [iwElbo_def, ← hmp.hasLaw.integral_comp (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [isEstimator_one, Function.comp_apply,
    Fin.sum_univ_eq_sum_range (fun i ↦ isWeight p q (ω i))]

/-- **The importance-weighted bound with one sample split off.** For a probability measure `q`,
the bound `L_(n+1)` is the integral of `log ((n + 1)⁻¹ (w(z) + ∑_i w(z' i)))` against the product
`q ⊗ qⁿ` of the law of one sample `z` and of `n` others `z'`. -/
theorem iwElbo_add_one_eq_integral_prod (p q : Measure Z) [IsProbabilityMeasure q] (n : ℕ) :
    iwElbo p q (n + 1) =
      ∫ x, Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i)))
        ∂q.prod (Measure.pi fun _ : Fin n ↦ q) := by
  rw [iwElbo_eq_integral_pi, integral_pi_succ]
  simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply]

end FiniteSample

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

/-- For a finite model and a probability proposal dominated by it, the evidence gap is
the relative entropy from the normalized model when the log-weight is integrable. -/
theorem klDiv_inv_smul_eq_ofReal_log_sub_elbo [IsProbabilityMeasure r] (hrp : r ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p r z)) r) :
    klDiv r ((p Set.univ)⁻¹ • p) = ENNReal.ofReal (Real.log (p.real Set.univ) - elbo p r) := by
  rw [← elbo_add_toReal_klDiv_eq_log hrp hlog, add_sub_cancel_left,
    ENNReal.ofReal_toReal (klDiv_inv_smul_ne_top hrp (log_isWeight_eq_llr p r ▸ hlog))]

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

/-- At the posterior `(p Z)⁻¹ • p` of a finite measure `p`, the evidence lower bound is the
log-evidence `log p(Z)`, since the log-likelihood ratio of `p` against the posterior is almost
everywhere the constant `log p(Z)`. For `p = 0` both sides are the junk value `0`. -/
@[simp]
theorem elbo_inv_smul_self (p : Measure Z) [IsFiniteMeasure p] :
    elbo p ((p Set.univ)⁻¹ • p) = Real.log (p.real Set.univ) := by
  rcases eq_zero_or_neZero p with rfl | _
  · simp
  have hconst : llr p ((p Set.univ)⁻¹ • p) =ᵐ[(p Set.univ)⁻¹ • p]
      fun _ ↦ Real.log (p.real Set.univ) := by
    refine smul_absolutelyContinuous.ae_le ?_
    filter_upwards [llr_inv_smul_ae_eq (AbsolutelyContinuous.refl p), llr_self p] with z hz hz'
    rw [hz, hz', Pi.zero_apply, sub_zero]
  simp [elbo_eq_integral_llr, integral_congr_ae hconst]

/-- **The gap of the evidence lower bound controls posterior expectations.** For a finite measure
`p`, a probability measure `r ≪ p` with `log (dp/dr)` integrable under `r`, and a function bounded
in norm by `C` almost everywhere for `p`, the integrals of the function against `r` and against
the posterior `(p Z)⁻¹ • p` differ by at most `C * √(2 * (log p(Z) - elbo p r))`. So a
proposal whose evidence lower bound is close to the log-evidence has expectations close to the
posterior ones, uniformly over bounded functions. -/
theorem norm_integral_sub_integral_inv_smul_le_mul_sqrt_log_sub_elbo [IsProbabilityMeasure r]
    (hrp : r ≪ p) (hlog : Integrable (fun z ↦ Real.log (isWeight p r z)) r) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Z → E} {C : ℝ} (hf : AEStronglyMeasurable f p)
    (hC : ∀ᵐ z ∂p, ‖f z‖ ≤ C) :
    ‖∫ z, f z ∂r - ∫ z, f z ∂((p Set.univ)⁻¹ • p)‖ ≤
      C * √(2 * (Real.log (p.real Set.univ) - elbo p r)) := by
  have : NeZero p := ⟨measure_univ_pos.1 (hrp.pos_mono (measure_univ_pos.2 (NeZero.ne r)))⟩
  exact norm_integral_sub_integral_le_mul_sqrt_of_klDiv_le (hf.smul_measure _)
    (ae_smul_measure hC _) (klDiv_inv_smul_eq_ofReal_log_sub_elbo hrp hlog).le

end Identity

end MeasureTheory.Measure
