/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Augmented
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Relative entropy of the augmented proposal and the two gaps

Let `p` be a measure on a measurable space `Z` (the model at a fixed observation), `q` a
probability measure (the proposal), and `w = dp/dq` the importance weight (`TauCeti.isWeight`).
The augmented proposal `iwJoint p q n` (`MeasureTheory.Measure.iwJoint`) is the law on
`Z × (Fin n → Z)` of selecting one of `n + 1` independent samples of `q` with probability
proportional to its weight and returning it together with the `n` others. Write
`ρ_n = (iwJoint p q n).fst` for the law of the selected sample.

This file proves Domke and Sheldon's relative-entropy identity and its chain-rule decomposition:

* **The chain rule** (`MeasureTheory.Measure.klDiv_iwJoint_eq_add`): for any measure `p` and any
  probability measure `q`,

    `KL(iwJoint p q n ‖ ((p Z)⁻¹ • p) ⊗ qⁿ) = KL(ρ_n ‖ (p Z)⁻¹ • p) + KL(iwJoint p q n ‖ ρ_n ⊗ qⁿ)`.

* **The second gap** (`MeasureTheory.Measure.klDiv_iwJoint_fst_prod_eq`,
  `MeasureTheory.Measure.iwElbo_add_toReal_klDiv_eq_elbo_fst_iwJoint`,
  `MeasureTheory.Measure.iwElbo_le_elbo_fst_iwJoint`): for σ-finite `p` and a probability measure
  `q ≪ p` with `log w` integrable under `q`, `ρ_n` and `q` are mutually absolutely continuous
  with `ρ_n ≤ (n + 1) • q`, `log (dp/dρ_n)` is `ρ_n`-integrable, and

    `KL(iwJoint p q n ‖ ρ_n ⊗ qⁿ) = ENNReal.ofReal (elbo p ρ_n - L_(n+1))`,

  so `L_(n+1) ≤ elbo p ρ_n` (Domke–Sheldon, Theorem 2).
* **The first gap and the augmented divergence** (Domke–Sheldon, Theorem 1, eq. (7), and Theorem 2,
  eq. (8)): when `p` is finite, the evidence lower bound identity
  (`MeasureTheory.Measure.elbo_add_toReal_klDiv_eq_log`) applies to `ρ_n` and gives
  `elbo p ρ_n + KL(ρ_n ‖ posterior) = log p(Z)` and `elbo p ρ_n ≤ log p(Z)`. Adding the two gaps
  via the chain rule yields

    `KL(iwJoint p q n ‖ posterior ⊗ qⁿ) = ENNReal.ofReal (log p(Z) - L_(n+1))`

  (`MeasureTheory.Measure.klDiv_iwJoint_eq`,
  `MeasureTheory.Measure.isProbabilityMeasure_iwJoint_and_klDiv_eq`,
  `MeasureTheory.Measure.klDiv_iwJoint_eq_add_and_iwElbo_le_elbo`).

## Implementation notes

None of these results requires `p ≪ q`. The second gap compares `iwJoint p q n` with `ρ_n ⊗ qⁿ`,
both of which are absolutely continuous with respect to `q ⊗ qⁿ`, so the singular part of `p` with
respect to `q` never enters; combining it with the evidence lower bound identity for `ρ_n`
(which likewise does not assume `p ≪ ρ_n`) via the unconditional chain rule gives the augmented
relative-entropy identity directly, without assuming `p ≪ q`.

The hypothesis `q ≪ p` cannot be dropped: when `p` vanishes on a set charged by `q`, `iwJoint`
can have mass strictly below `1`, and `Real.log 0 = 0` can make `L_1` exceed `log p(Z)`.
Finiteness of `p` is also needed for the augmented divergence identity, as illustrated by
concrete examples at the end of the file.

## Main results

* `MeasureTheory.Measure.iwJoint_le_smul`, `MeasureTheory.Measure.fst_iwJoint_le_smul`:
  domination of `iwJoint p q n` by `(n + 1) • (q ⊗ qⁿ)` and of `ρ_n` by `(n + 1) • q`.
* `MeasureTheory.Measure.fst_iwJoint_absolutelyContinuous_right`,
  `MeasureTheory.Measure.fst_iwJoint_absolutelyContinuous_left`,
  `MeasureTheory.Measure.right_absolutelyContinuous_fst_iwJoint`,
  `MeasureTheory.Measure.isProbabilityMeasure_fst_iwJoint`,
  `MeasureTheory.Measure.integrable_log_isWeight_fst_iwJoint`: bridge lemmas for `ρ_n`.
* `MeasureTheory.Measure.klDiv_iwJoint_fst_prod_eq`,
  `MeasureTheory.Measure.iwElbo_add_toReal_klDiv_eq_elbo_fst_iwJoint`,
  `MeasureTheory.Measure.iwElbo_le_elbo_fst_iwJoint`: the second gap and `L_(n+1) ≤ elbo p ρ_n`
  for σ-finite `p`.
* `MeasureTheory.Measure.klDiv_iwJoint_eq_add`: unconditional chain-rule decomposition.
* `MeasureTheory.Measure.klDiv_iwJoint_eq`,
  `MeasureTheory.Measure.isProbabilityMeasure_iwJoint_and_klDiv_eq`: Domke–Sheldon Theorem 1,
  eq. (7).
* `MeasureTheory.Measure.klDiv_fst_iwJoint_le`,
  `MeasureTheory.Measure.elbo_fst_iwJoint_add_toReal_klDiv_eq_log`,
  `MeasureTheory.Measure.elbo_fst_iwJoint_le_log`,
  `MeasureTheory.Measure.klDiv_iwJoint_eq_add_and_iwElbo_le_elbo`: the first gap and
  Domke–Sheldon Theorem 2, eq. (8).

## References

* Justin Domke and Daniel Sheldon, *Importance weighting and variational inference*,
  NeurIPS 2018; arXiv:1808.09034, Theorem 1, eq. (7), p. 3; Theorem 2 and eq. (8), p. 4;
  proofs in Appendix A.2, pp. 14–15.
-/

public section

open MeasureTheory InformationTheory Finset TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {Z : Type*} {mZ : MeasurableSpace Z} {p q : Measure Z}

/-! ### Domination, marginals, and bridge lemmas -/

/-- The augmented proposal is dominated by `(n + 1) • (q ⊗ qⁿ)`, since the selection probability
`w(z) / (w(z) + ∑_i w(z' i))` is at most `1`. -/
theorem iwJoint_le_smul (p q : Measure Z) (n : ℕ) :
    iwJoint p q n ≤ (n + 1 : ℝ≥0) • q.prod (Measure.pi fun _ : Fin n ↦ q) := by
  rw [iwJoint_def, ENNReal.smul_def, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ isWeight p q x.fst := isWeight_nonneg p q _
  have hsum : 0 ≤ ∑ i, isWeight p q (x.snd i) := sum_nonneg fun _ _ ↦ isWeight_nonneg p q _
  have hdiv : isWeight p q x.fst / (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i)) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right hsum) (add_nonneg hnn hsum)
  have hle : isWeight p q x.fst /
      ((n + 1 : ℝ)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))) ≤ n + 1 := by
    rw [div_mul_eq_div_div, div_inv_eq_mul, mul_div_right_comm, mul_comm]
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (mul_one _)
  calc ENNReal.ofReal (isWeight p q x.fst /
        ((n + 1 : ℝ)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))))
      ≤ ENNReal.ofReal ((n : ℝ) + 1) := ENNReal.ofReal_le_ofReal hle
    _ = ((n + 1 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
        simp

/-- The first marginal of `iwJoint p q n` (the law of the selected sample) is dominated by
`(n + 1) • q`. -/
theorem fst_iwJoint_le_smul (p q : Measure Z) [IsProbabilityMeasure q] (n : ℕ) :
    (iwJoint p q n).fst ≤ (n + 1 : ℝ≥0) • q := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  calc (iwJoint p q n).fst s = iwJoint p q n (Prod.fst ⁻¹' s) := Measure.fst_apply hs
    _ ≤ ((n + 1 : ℝ≥0) • q.prod (Measure.pi fun _ : Fin n ↦ q)) (Prod.fst ⁻¹' s) :=
        Measure.le_iff'.1 (iwJoint_le_smul p q n) _
    _ = ((n + 1 : ℝ≥0) • q) s := by
        rw [smul_apply, smul_apply, ← Measure.fst_apply hs, Measure.fst_prod]

/-- The first marginal of `iwJoint p q n` is absolutely continuous with respect to `q`, with no
assumptions on `p` or `q`. -/
theorem fst_iwJoint_absolutelyContinuous_right (p q : Measure Z) (n : ℕ) :
    (iwJoint p q n).fst ≪ q :=
  Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ nonpos_iff_eq_zero.1 <|
    calc (iwJoint p q n).fst s = iwJoint p q n (s ×ˢ Set.univ) := by
          rw [Measure.fst_apply hs, ← Set.prod_univ]
      _ ≤ ((n + 1 : ℝ≥0) • q.prod (Measure.pi fun _ : Fin n ↦ q)) (s ×ˢ Set.univ) :=
          Measure.le_iff'.1 (iwJoint_le_smul p q n) _
      _ ≤ (n + 1 : ℝ≥0) • (q s * (Measure.pi fun _ : Fin n ↦ q) Set.univ) := by
          rw [smul_apply]
          exact mul_le_mul_right (Measure.prod_prod_le _ _ _ _) _
      _ = 0 := by simp [hqs]

/-- If `q ≪ p`, the first marginal of `iwJoint p q n` is absolutely continuous with respect to
`p`. -/
theorem fst_iwJoint_absolutelyContinuous_left (hqp : q ≪ p) (n : ℕ) :
    (iwJoint p q n).fst ≪ p :=
  (fst_iwJoint_absolutelyContinuous_right p q n).trans hqp

/-- For σ-finite `p` and a probability measure `q ≪ p`, `q` is absolutely continuous with respect
to the first marginal `(iwJoint p q n).fst` (so `q` and `(iwJoint p q n).fst` are mutually
absolutely continuous). -/
theorem right_absolutelyContinuous_fst_iwJoint [SigmaFinite p] [IsProbabilityMeasure q]
    (hqp : q ≪ p) (n : ℕ) : q ≪ (iwJoint p q n).fst := by
  have hQ_P : q.prod (Measure.pi fun _ : Fin n ↦ q) ≪ iwJoint p q n := by
    rw [iwJoint_def]
    refine absolutelyContinuous_withDensity_ofReal (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_isWeight_pos hqp)] with x hx
    exact div_pos hx (mul_pos (by positivity)
      (add_pos_of_pos_of_nonneg hx (sum_nonneg fun _ _ ↦ isWeight_nonneg p q _)))
  have h : (q.prod (Measure.pi fun _ : Fin n ↦ q)).fst ≪ (iwJoint p q n).fst :=
    hQ_P.map measurable_fst
  rwa [Measure.fst_prod] at h

/-- For σ-finite `p` and a probability measure `q ≪ p`, the first marginal of `iwJoint p q n` is a
probability measure. -/
theorem isProbabilityMeasure_fst_iwJoint [SigmaFinite p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (n : ℕ) : IsProbabilityMeasure (iwJoint p q n).fst := by
  have := isProbabilityMeasure_iwJoint (n := n) hqp
  infer_instance

/-- For σ-finite `p` and a finite measure `q ≪ p` with `log (dp/dq)` integrable under `q`, the
log-weight `log (dp/dρ_n)` of the first marginal `ρ_n = (iwJoint p q n).fst` is integrable under
`ρ_n`. The proposal `q` need not dominate `p`. -/
theorem integrable_log_isWeight_fst_iwJoint [SigmaFinite p] [IsFiniteMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    Integrable (fun z ↦ Real.log (isWeight p (iwJoint p q n).fst z)) (iwJoint p q n).fst := by
  set c : ℝ≥0 := (n + 1 : ℝ≥0) * (q Set.univ).toNNReal ^ n
  have hle : (iwJoint p q n).fst ≤ c • q := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    calc (iwJoint p q n).fst s = iwJoint p q n (s ×ˢ Set.univ) := by
          rw [Measure.fst_apply hs, ← Set.prod_univ]
      _ ≤ ((n + 1 : ℝ≥0) • q.prod (Measure.pi fun _ : Fin n ↦ q)) (s ×ˢ Set.univ) :=
          Measure.le_iff'.1 (iwJoint_le_smul p q n) _
      _ = (c • q) s := by
          simp only [c, smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.prod_prod,
            Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_toNNReal (measure_ne_top q _)]
          ring
  rw [log_isWeight_eq_llr]
  exact TauCeti.integrable_llr_of_le_smul_of_integrable_llr
    (fst_iwJoint_absolutelyContinuous_left hqp n) hle (log_isWeight_eq_llr p q ▸ hlog)

/-- At `n = 0`, for σ-finite `p` and `q` with `q ≪ p`, the weight is positive `q`-almost
everywhere, so `iwJoint p q 0` is `q ⊗ q⁰`. -/
theorem iwJoint_zero [SigmaFinite p] [SigmaFinite q] (hqp : q ≪ p) :
    iwJoint p q 0 = q.prod (Measure.pi fun _ : Fin 0 ↦ q) := by
  have : ∀ _ : Fin 0, IsProbabilityMeasure q := Fin.elim0
  rw [iwJoint_def]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_isWeight_pos hqp)] with x hx
  simp [div_self hx.ne']

/-- At `n = 0`, for σ-finite `p` and `q` with `q ≪ p`, the first marginal of `iwJoint p q 0` is
`q` itself. -/
theorem fst_iwJoint_zero [SigmaFinite p] [SigmaFinite q] (hqp : q ≪ p) :
    (iwJoint p q 0).fst = q := by
  have : ∀ _ : Fin 0, IsProbabilityMeasure q := Fin.elim0
  rw [iwJoint_zero hqp, Measure.fst_prod]

/-! ### The second gap -/

/-- Under `iwJoint p q n`, the logarithm of the average of the `n + 1` weights integrates to the
importance-weighted bound `L_(n+1)`: by the symmetry of `MeasureTheory.Measure.integral_iwJoint`,
summing the selection probabilities over all `n + 1` positions gives `1` almost surely. -/
theorem integral_log_inv_mul_add_sum_isWeight_iwJoint [SigmaFinite p] [IsProbabilityMeasure q]
    (hqp : q ≪ p) (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    ∫ x, Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i)))
        ∂iwJoint p q n = iwElbo p q (n + 1) := by
  have hint : Integrable
      (fun x : Z × (Fin n → Z) ↦
        Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))))
      (iwJoint p q n) :=
    (hlog.log_inv_mul_add_sum_isWeight n).smul_measure_nnreal.mono_measure (iwJoint_le_smul p q n)
  rw [integral_iwJoint hint, iwElbo_eq_integral_pi]
  refine integral_congr_ae ?_
  filter_upwards [ae_forall_isWeight_pos (X := fun j (y : Fin (n + 1) → Z) ↦ y j) hqp
    fun j ↦ (measurePreserving_eval (fun _ ↦ q) j).hasLaw] with y hy
  have hsum (m : Fin (n + 1)) :
      isWeight p q (y m) + ∑ i, isWeight p q (Fin.removeNth m y i) = ∑ j, isWeight p q (y j) := by
    rw [Fin.sum_univ_succAbove _ m]
    simp [Fin.removeNth_apply]
  have hpos : 0 < ∑ j, isWeight p q (y j) := sum_pos (fun j _ ↦ hy j) univ_nonempty
  simp_rw [smul_eq_mul, hsum, ← sum_mul, ← sum_div, div_self hpos.ne', one_mul]
  norm_cast

/-- The augmented proposal is absolutely continuous with respect to `ρ_n ⊗ qⁿ`, with
log-likelihood ratio `llr p ρ_n z - log ((n + 1)⁻¹ (w(z) + ∑_i w(z' i)))` almost everywhere. -/
private theorem ac_and_llr_iwJoint_fst_prod [SigmaFinite p] [IsProbabilityMeasure q]
    (hqp : q ≪ p) (n : ℕ) :
    iwJoint p q n ≪ (iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q) ∧
      llr (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q)) =ᵐ[
        iwJoint p q n]
      fun x ↦ llr p (iwJoint p q n).fst x.fst -
        Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))) := by
  set ρ := (iwJoint p q n).fst
  set qn := Measure.pi fun _ : Fin n ↦ q
  set Q := q.prod qn
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_fst_iwJoint hqp n
  have hρq : ρ ≪ q := fst_iwJoint_absolutelyContinuous_right p q n
  have hqρ : q ≪ ρ := right_absolutelyContinuous_fst_iwJoint hqp n
  have hρ_eq : ρ.prod qn = Q.withDensity fun x ↦ ENNReal.ofReal (isWeight ρ q x.fst) := by
    have h1 : ρ = q.withDensity fun z ↦ ENNReal.ofReal (isWeight ρ q z) :=
      (Measure.withDensity_rnDeriv_eq ρ q hρq).symm.trans
        (withDensity_congr_ae ofReal_isWeight_ae_eq.symm)
    conv_lhs => rw [h1]
    exact prod_withDensity_left (by fun_prop)
  have hP_Q : iwJoint p q n ≪ Q := Measure.absolutelyContinuous_of_le_smul (iwJoint_le_smul p q n)
  have hP_ac : iwJoint p q n ≪ ρ.prod qn := hP_Q.trans <| hρ_eq ▸
    absolutelyContinuous_withDensity_ofReal (by fun_prop)
      (Measure.quasiMeasurePreserving_fst.ae (ae_isWeight_pos hqρ))
  refine ⟨hP_ac, ?_⟩
  have hllr_dens : llr (iwJoint p q n) (ρ.prod qn) =ᵐ[iwJoint p q n]
      fun x ↦ Real.log (isWeight p q x.fst /
          ((n + 1 : ℝ)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i)))) -
        Real.log (isWeight ρ q x.fst) := by
    rw [iwJoint_def, hρ_eq] at hP_ac ⊢
    exact TauCeti.llr_withDensity_ofReal_ae_eq (by fun_prop) (by fun_prop) hP_ac
  have hchain : ∀ᵐ x ∂iwJoint p q n, llr p ρ x.fst = llr p q x.fst - llr ρ q x.fst :=
    (MeasurePreserving.mk measurable_fst (rfl : (iwJoint p q n).map Prod.fst = ρ)
      |>.quasiMeasurePreserving.ae)
      (TauCeti.llr_ae_eq_llr_sub_llr (fst_iwJoint_absolutelyContinuous_left hqp n) hρq)
  filter_upwards [hllr_dens, hchain,
    hP_Q.ae_le (Measure.quasiMeasurePreserving_fst.ae (ae_isWeight_pos hqp))] with x h1 h2 hx
  have hR_pos : 0 < ((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i)) :=
    mul_pos (by positivity)
      (add_pos_of_pos_of_nonneg hx (sum_nonneg fun _ _ ↦ isWeight_nonneg p q _))
  rw [h1, h2, Real.log_div hx.ne' hR_pos.ne', ← log_isWeight_eq_llr, ← log_isWeight_eq_llr]
  ring

/-- The log-likelihood ratio of `iwJoint p q n` against `ρ_n ⊗ qⁿ` is integrable and integrates to
`elbo p ρ_n - L_(n+1)`. -/
private theorem integrable_and_integral_llr_iwJoint_fst_prod [SigmaFinite p]
    [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    Integrable (llr (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q)))
        (iwJoint p q n) ∧
      ∫ x, llr (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q)) x
          ∂iwJoint p q n =
        elbo p (iwJoint p q n).fst - iwElbo p q (n + 1) := by
  have hllr := (ac_and_llr_iwJoint_fst_prod hqp n).2
  have hint1 : Integrable (fun x ↦ llr p (iwJoint p q n).fst x.fst) (iwJoint p q n) :=
    (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable
      measurable_fst.aemeasurable).1
      (log_isWeight_eq_llr p (iwJoint p q n).fst ▸ integrable_log_isWeight_fst_iwJoint hqp hlog n)
  have hintR : Integrable
      (fun x : Z × (Fin n → Z) ↦
        Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))))
      (iwJoint p q n) :=
    (hlog.log_inv_mul_add_sum_isWeight n).smul_measure_nnreal.mono_measure (iwJoint_le_smul p q n)
  refine ⟨(integrable_congr hllr).2 (hint1.sub hintR), ?_⟩
  rw [integral_congr_ae hllr, integral_sub hint1 hintR,
    ← integral_map measurable_fst.aemeasurable (measurable_llr _ _).aestronglyMeasurable,
    ← Measure.fst, ← elbo_eq_integral_llr,
    integral_log_inv_mul_add_sum_isWeight_iwJoint hqp hlog n]

/-- **The second gap**: for σ-finite `p` and a probability measure `q ≪ p` with `log (dp/dq)`
integrable under `q`, the relative entropy of `iwJoint p q n` from `(iwJoint p q n).fst ⊗ qⁿ` is
`ENNReal.ofReal (elbo p (iwJoint p q n).fst - L_(n+1))`. Neither `IsFiniteMeasure p` nor `p ≪ q`
is needed. -/
theorem klDiv_iwJoint_fst_prod_eq [SigmaFinite p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q)) =
      ENNReal.ofReal (elbo p (iwJoint p q n).fst - iwElbo p q (n + 1)) := by
  have := isProbabilityMeasure_iwJoint (n := n) hqp
  have := isProbabilityMeasure_fst_iwJoint hqp n
  have hac := (ac_and_llr_iwJoint_fst_prod hqp n).1
  obtain ⟨hint, heq⟩ := integrable_and_integral_llr_iwJoint_fst_prod hqp hlog n
  rw [klDiv_of_ac_of_integrable hac hint, heq, probReal_univ, probReal_univ, add_sub_cancel_right]

/-- **Domke–Sheldon, Theorem 2**: for σ-finite `p` and a probability measure `q ≪ p` with
`log (dp/dq)` integrable under `q`, the importance-weighted bound `L_(n+1)` lies below the
evidence lower bound of the selected sample `(iwJoint p q n).fst`. Neither `IsFiniteMeasure p` nor
`p ≪ q` is needed. -/
theorem iwElbo_le_elbo_fst_iwJoint [SigmaFinite p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    iwElbo p q (n + 1) ≤ elbo p (iwJoint p q n).fst := by
  have := isProbabilityMeasure_iwJoint (n := n) hqp
  have := isProbabilityMeasure_fst_iwJoint hqp n
  have hac := (ac_and_llr_iwJoint_fst_prod hqp n).1
  obtain ⟨hint, heq⟩ := integrable_and_integral_llr_iwJoint_fst_prod hqp hlog n
  have hnn := integral_llr_add_sub_measure_univ_nonneg hac hint
  rw [heq, probReal_univ, probReal_univ, add_sub_cancel_right] at hnn
  linarith

/-- **The second gap in `ℝ`**: for σ-finite `p` and a probability measure `q ≪ p` with
`log (dp/dq)` integrable under `q`, `L_(n+1)` plus the relative entropy of `iwJoint p q n` from
`(iwJoint p q n).fst ⊗ qⁿ` equals `elbo p (iwJoint p q n).fst`. -/
theorem iwElbo_add_toReal_klDiv_eq_elbo_fst_iwJoint [SigmaFinite p] [IsProbabilityMeasure q]
    (hqp : q ≪ p) (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    iwElbo p q (n + 1) +
        (klDiv (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q))).toReal =
      elbo p (iwJoint p q n).fst := by
  rw [klDiv_iwJoint_fst_prod_eq hqp hlog n,
    ENNReal.toReal_ofReal (sub_nonneg.2 (iwElbo_le_elbo_fst_iwJoint hqp hlog n)),
    add_sub_cancel]

/-! ### The chain rule, the first gap, and the augmented relative entropy -/

/-- **Chain-rule decomposition of the augmented relative entropy.** For any measure `p` and any
probability measure `q`, the relative entropy of `iwJoint p q n` from `((p Z)⁻¹ • p) ⊗ qⁿ` splits
into the relative entropy of its first marginal from `(p Z)⁻¹ • p` plus its relative entropy from
the product of its first marginal with `qⁿ`. Neither finiteness of `p`, `q ≪ p`, nor integrability
is needed. -/
theorem klDiv_iwJoint_eq_add (p q : Measure Z) [IsProbabilityMeasure q] (n : ℕ) :
    klDiv (iwJoint p q n) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin n ↦ q)) =
      klDiv (iwJoint p q n).fst ((p Set.univ)⁻¹ • p) +
        klDiv (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q)) := by
  have : IsFiniteMeasure ((p Set.univ)⁻¹ • p) := ⟨by
    rw [smul_apply, smul_eq_mul]
    by_cases h0 : p Set.univ = 0
    · simp [h0]
    · by_cases ht : p Set.univ = ∞
      · simp [ht]
      · rw [ENNReal.inv_mul_cancel h0 ht]
        exact ENNReal.one_lt_top⟩
  exact TauCeti.klDiv_eq_klDiv_fst_add_klDiv_prod

/-- **The first gap**: the evidence lower bound of the selected sample `(iwJoint p q n).fst` plus
its relative entropy from the posterior is the log-evidence `log p(Z)`. -/
theorem elbo_fst_iwJoint_add_toReal_klDiv_eq_log [IsFiniteMeasure p] [IsProbabilityMeasure q]
    (hqp : q ≪ p) (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    elbo p (iwJoint p q n).fst + (klDiv (iwJoint p q n).fst ((p Set.univ)⁻¹ • p)).toReal =
      Real.log (p.real Set.univ) := by
  have := isProbabilityMeasure_fst_iwJoint hqp n
  exact elbo_add_toReal_klDiv_eq_log (fst_iwJoint_absolutelyContinuous_left hqp n)
    (integrable_log_isWeight_fst_iwJoint hqp hlog n)

/-- The evidence lower bound of the selected sample `(iwJoint p q n).fst` lies below the
log-evidence `log p(Z)`. -/
theorem elbo_fst_iwJoint_le_log [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    elbo p (iwJoint p q n).fst ≤ Real.log (p.real Set.univ) := by
  have := isProbabilityMeasure_fst_iwJoint hqp n
  exact elbo_le_log (fst_iwJoint_absolutelyContinuous_left hqp n)
    (integrable_log_isWeight_fst_iwJoint hqp hlog n)

/-- The extended-real form of the first gap: `KL(ρ_n ‖ posterior) = ofReal (log p(Z) - elbo p ρ_n)`.
-/
theorem klDiv_fst_iwJoint_eq [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n).fst ((p Set.univ)⁻¹ • p) =
      ENNReal.ofReal (Real.log (p.real Set.univ) - elbo p (iwJoint p q n).fst) := by
  have := isProbabilityMeasure_fst_iwJoint hqp n
  have hfin : klDiv (iwJoint p q n).fst ((p Set.univ)⁻¹ • p) ≠ ∞ :=
    klDiv_inv_smul_ne_top (fst_iwJoint_absolutelyContinuous_left hqp n)
      (log_isWeight_eq_llr p _ ▸ integrable_log_isWeight_fst_iwJoint hqp hlog n)
  rw [← ENNReal.ofReal_toReal hfin, ← elbo_fst_iwJoint_add_toReal_klDiv_eq_log hqp hlog n,
    add_sub_cancel_left]

/-- **The gap is a relative entropy** (Domke–Sheldon, Theorem 1, eq. (7)). For a finite model `p`
and a probability measure `q ≪ p` with `log (dp/dq)` integrable under `q`, the relative entropy of
the augmented proposal `iwJoint p q n` from the augmented posterior `((p Z)⁻¹ • p) ⊗ qⁿ` is
`ENNReal.ofReal (log p(Z) - L_(n+1))`. The proposal `q` need not dominate `p`. -/
theorem klDiv_iwJoint_eq [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin n ↦ q)) =
      ENNReal.ofReal (Real.log (p.real Set.univ) - iwElbo p q (n + 1)) := by
  rw [klDiv_iwJoint_eq_add, klDiv_fst_iwJoint_eq hqp hlog n, klDiv_iwJoint_fst_prod_eq hqp hlog n,
    ← ENNReal.ofReal_add (sub_nonneg.2 (elbo_fst_iwJoint_le_log hqp hlog n))
      (sub_nonneg.2 (iwElbo_le_elbo_fst_iwJoint hqp hlog n)),
    sub_add_sub_cancel]

/-- Under the hypotheses of `MeasureTheory.Measure.klDiv_iwJoint_eq`, the relative entropy of
`iwJoint p q n` from the augmented posterior is finite. -/
theorem klDiv_iwJoint_ne_top [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin n ↦ q)) ≠ ∞ := by
  rw [klDiv_iwJoint_eq hqp hlog n]
  exact ENNReal.ofReal_ne_top

/-- The real-valued form of `MeasureTheory.Measure.klDiv_iwJoint_eq`: the relative entropy of
`iwJoint p q n` from the augmented posterior equals `log p(Z) - L_(n+1)`. -/
theorem toReal_klDiv_iwJoint_eq [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    (klDiv (iwJoint p q n) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin n ↦ q))).toReal =
      Real.log (p.real Set.univ) - iwElbo p q (n + 1) := by
  rw [klDiv_iwJoint_eq hqp hlog n,
    ENNReal.toReal_ofReal (sub_nonneg.2 <|
      (iwElbo_le_elbo_fst_iwJoint hqp hlog n).trans (elbo_fst_iwJoint_le_log hqp hlog n))]

/-- The relative entropy of the selected sample `(iwJoint p q n).fst` from the posterior is at most
`ENNReal.ofReal (log p(Z) - L_(n+1))`. -/
theorem klDiv_fst_iwJoint_le [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n).fst ((p Set.univ)⁻¹ • p) ≤
      ENNReal.ofReal (Real.log (p.real Set.univ) - iwElbo p q (n + 1)) := by
  rw [← klDiv_iwJoint_eq hqp hlog n, klDiv_iwJoint_eq_add]
  exact le_self_add

/-- Domke–Sheldon, Theorem 1, eq. (7): for a finite model `p` and a probability measure `q ≪ p`
with `log (dp/dq)` integrable under `q`, `iwJoint p q n` is a probability measure and its relative
entropy from `((p Z)⁻¹ • p) ⊗ qⁿ` is `ENNReal.ofReal (log p(Z) - L_(n+1))`. -/
theorem isProbabilityMeasure_iwJoint_and_klDiv_eq (p q : Measure Z) [IsFiniteMeasure p]
    [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    IsProbabilityMeasure (iwJoint p q n) ∧
      klDiv (iwJoint p q n) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin n ↦ q)) =
        ENNReal.ofReal (Real.log (p.real Set.univ) - iwElbo p q (n + 1)) :=
  ⟨isProbabilityMeasure_iwJoint hqp, klDiv_iwJoint_eq hqp hlog n⟩

/-- Domke–Sheldon, Theorem 2 and eq. (8): the augmented relative entropy splits into the
divergence of the first marginal from the posterior plus the divergence of `iwJoint p q n` from
the product of its first marginal with `qⁿ`, and `L_(n+1) ≤ elbo p (iwJoint p q n).fst ≤ log p(Z)`.
-/
theorem klDiv_iwJoint_eq_add_and_iwElbo_le_elbo (p q : Measure Z) [IsFiniteMeasure p]
    [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin n ↦ q)) =
        klDiv (iwJoint p q n).fst ((p Set.univ)⁻¹ • p) +
          klDiv (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q)) ∧
      iwElbo p q (n + 1) ≤ elbo p (iwJoint p q n).fst ∧
      elbo p (iwJoint p q n).fst ≤ Real.log (p.real Set.univ) :=
  ⟨klDiv_iwJoint_eq_add p q n, iwElbo_le_elbo_fst_iwJoint hqp hlog n,
    elbo_fst_iwJoint_le_log hqp hlog n⟩

/-! ### Concrete checks and sharpness examples -/

section Examples

/-- The uniform proposal `q = (1/2, 1/2)` on `Bool`. -/
private noncomputable def twoPointQ : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- The model `p = (1/4, 3/4)` on `Bool` (evidence `1`, weights `1/2` and `3/2`). -/
private noncomputable def twoPointP : Measure Bool :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true

private lemma twoPointQ_prob : IsProbabilityMeasure twoPointQ := by
  refine ⟨?_⟩
  simp only [twoPointQ, add_apply, smul_apply, smul_eq_mul, dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma twoPointP_univ : twoPointP Set.univ = 1 := by
  simp only [twoPointP, add_apply, smul_apply, smul_eq_mul, dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma twoPointP_fin : IsFiniteMeasure twoPointP :=
  ⟨by rw [twoPointP_univ]; exact ENNReal.one_lt_top⟩

private lemma twoPointQ_ac_P : twoPointQ ≪ twoPointP :=
  TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ by
    cases b <;> simp [twoPointP]

private lemma isWeight_twoPoint (b : Bool) :
    isWeight twoPointP twoPointQ b = if b then 3 / 2 else 1 / 2 := by
  have := twoPointQ_prob
  have := twoPointP_fin
  have hq0 : twoPointQ {b} ≠ 0 := by cases b <;> simp [twoPointQ]
  rw [isWeight_def, Measure.rnDeriv_eq_measure_singleton_div hq0 (measure_ne_top _ _),
    ENNReal.toReal_div]
  cases b <;> norm_num [twoPointP, twoPointQ]

private lemma twoPointQ_prod_singleton (x : Bool × (Fin 1 → Bool)) :
    (twoPointQ.prod (Measure.pi fun _ : Fin 1 ↦ twoPointQ)) {x} = 1 / 4 := by
  have := twoPointQ_prob
  have hpi (g : Fin 1 → Bool) : Measure.pi (fun _ : Fin 1 ↦ twoPointQ) {g} = 1 / 2 := by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [Fin.prod_univ_one]
    cases g 0 <;> simp [twoPointQ]
  rw [← Prod.mk.eta (p := x), ← Set.singleton_prod_singleton, Measure.prod_prod, hpi]
  have hq (b : Bool) : twoPointQ {b} = 1 / 2 := by cases b <;> simp [twoPointQ]
  rw [hq, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
    ← ENNReal.ofReal_mul (by norm_num),
    show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  norm_num

private lemma iwElbo_twoPoint_two :
    iwElbo twoPointP twoPointQ 2 = (1 / 4 : ℝ) * Real.log (3 / 4) := by
  have := twoPointQ_prob
  rw [iwElbo_add_one_eq_integral_prod, integral_fintype .of_finite]
  have h14 : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by norm_num
  simp_rw [measureReal_def, twoPointQ_prod_singleton, h14, smul_eq_mul, Fin.sum_univ_one,
    isWeight_twoPoint, Fintype.sum_prod_type, Nat.cast_one]
  have hsum (a : Bool) :
      ∑ g : Fin 1 → Bool, (1 / 4 : ℝ) * Real.log (((1 : ℝ) + 1)⁻¹ *
          ((if a then 3 / 2 else 1 / 2) + if g 0 then 3 / 2 else 1 / 2)) =
        ∑ y : Bool, (1 / 4 : ℝ) * Real.log (((1 : ℝ) + 1)⁻¹ *
          ((if a then 3 / 2 else 1 / 2) + if y then 3 / 2 else 1 / 2)) :=
    (Equiv.funUnique (Fin 1) Bool).sum_comp
      (fun y : Bool ↦ (1 / 4 : ℝ) * Real.log (((1 : ℝ) + 1)⁻¹ *
        ((if a then 3 / 2 else 1 / 2) + if y then 3 / 2 else 1 / 2)))
  simp_rw [hsum]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  norm_num
  rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private lemma fst_iwJoint_twoPoint_one (b : Bool) :
    (iwJoint twoPointP twoPointQ 1).fst {b} =
      ENNReal.ofReal (if b then 5 / 8 else 3 / 8) := by
  have := twoPointQ_prob
  have := twoPointP_fin
  rw [Measure.fst_apply (measurableSet_singleton b), iwJoint_def,
    withDensity_apply _ (measurable_fst (measurableSet_singleton b)),
    ← lintegral_indicator (measurable_fst (measurableSet_singleton b)), lintegral_fintype]
  simp_rw [twoPointQ_prod_singleton, Fintype.sum_prod_type, Nat.cast_one]
  have hterm (a : Bool) :
      ∑ g : Fin 1 → Bool,
        (Prod.fst ⁻¹' {b}).indicator (fun x : Bool × (Fin 1 → Bool) ↦
          ENNReal.ofReal (isWeight twoPointP twoPointQ x.fst /
            ((1 + 1 : ℝ)⁻¹ * (isWeight twoPointP twoPointQ x.fst +
              ∑ i, isWeight twoPointP twoPointQ (x.snd i))))) (a, g) * (1 / 4) =
      if a = b then
        ∑ y : Bool, ENNReal.ofReal (isWeight twoPointP twoPointQ b /
          ((1 + 1 : ℝ)⁻¹ * (isWeight twoPointP twoPointQ b + isWeight twoPointP twoPointQ y))) *
            ENNReal.ofReal (1 / 4)
      else 0 := by
    by_cases hab : a = b
    · subst hab
      have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      simp only [Set.indicator_of_mem (show (a, _) ∈ Prod.fst ⁻¹' {a} by simp), ↓reduceIte,
        Fin.sum_univ_one, h14]
      exact (Equiv.funUnique (Fin 1) Bool).sum_comp
        (fun y : Bool ↦ ENNReal.ofReal (isWeight twoPointP twoPointQ a /
          ((1 + 1 : ℝ)⁻¹ * (isWeight twoPointP twoPointQ a + isWeight twoPointP twoPointQ y))) *
            ENNReal.ofReal (1 / 4))
    · simp [hab]
  simp_rw [hterm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, Fintype.sum_bool, isWeight_twoPoint]
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;>
    norm_num

/-- Running two-point check at `n = 0`: `L_1 = (1/2) log (3/4)`, the augmented divergence is
`(1/2) log (4/3)`, and the conditional divergence vanishes. -/
example :
    iwElbo twoPointP twoPointQ 1 = (1 / 2 : ℝ) * Real.log (3 / 4) ∧
      klDiv (iwJoint twoPointP twoPointQ 0)
          (((twoPointP Set.univ)⁻¹ • twoPointP).prod (Measure.pi fun _ : Fin 0 ↦ twoPointQ)) =
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (4 / 3)) ∧
      klDiv (iwJoint twoPointP twoPointQ 0)
          ((iwJoint twoPointP twoPointQ 0).fst.prod (Measure.pi fun _ : Fin 0 ↦ twoPointQ)) =
        0 := by
  have := twoPointQ_prob
  have := twoPointP_fin
  have hL1 : iwElbo twoPointP twoPointQ 1 = (1 / 2 : ℝ) * Real.log (3 / 4) := by
    rw [iwElbo_one, elbo_def, integral_fintype .of_finite]
    simp only [Fintype.sum_bool, isWeight_twoPoint, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
      measureReal_def]
    have hf : (twoPointQ {false}).toReal = 1 / 2 := by norm_num [twoPointQ]
    have ht : (twoPointQ {true}).toReal = 1 / 2 := by norm_num [twoPointQ]
    rw [hf, ht, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hL1, ?_, ?_⟩
  · rw [klDiv_iwJoint_eq twoPointQ_ac_P .of_finite 0, hL1, measureReal_def, twoPointP_univ,
      ENNReal.toReal_one, Real.log_one, zero_sub]
    congr 1
    rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv]
    ring
  · rw [iwJoint_zero twoPointQ_ac_P, Measure.fst_prod, klDiv_self]

/-- Running two-point check at `n = 1`: `L_2 = (1/4) log (3/4)`, the augmented divergence is
`(1/4) log (4/3)`, the selected sample has law `(3/8, 5/8)` with
`elbo p ρ_1 = (3/8) log (2/3) + (5/8) log (6/5)`, and
`KL(ρ_1 ‖ posterior) = (3/8) log (3/2) + (5/8) log (5/6)`. -/
example :
    iwElbo twoPointP twoPointQ 2 = (1 / 4 : ℝ) * Real.log (3 / 4) ∧
      klDiv (iwJoint twoPointP twoPointQ 1)
          (((twoPointP Set.univ)⁻¹ • twoPointP).prod (Measure.pi fun _ : Fin 1 ↦ twoPointQ)) =
        ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (4 / 3)) ∧
      elbo twoPointP (iwJoint twoPointP twoPointQ 1).fst =
        (3 / 8 : ℝ) * Real.log (2 / 3) + (5 / 8 : ℝ) * Real.log (6 / 5) ∧
      klDiv (iwJoint twoPointP twoPointQ 1).fst ((twoPointP Set.univ)⁻¹ • twoPointP) =
        ENNReal.ofReal ((3 / 8 : ℝ) * Real.log (3 / 2) + (5 / 8 : ℝ) * Real.log (5 / 6)) := by
  have := twoPointQ_prob
  have := twoPointP_fin
  have := isProbabilityMeasure_fst_iwJoint (p := twoPointP) (q := twoPointQ) twoPointQ_ac_P 1
  have hw (b : Bool) : isWeight twoPointP (iwJoint twoPointP twoPointQ 1).fst b =
      if b then 6 / 5 else 2 / 3 := by
    have h0 : (iwJoint twoPointP twoPointQ 1).fst {b} ≠ 0 := by
      rw [fst_iwJoint_twoPoint_one]
      cases b <;> simp
    rw [isWeight_def, Measure.rnDeriv_eq_measure_singleton_div h0 (measure_ne_top _ _),
      fst_iwJoint_twoPoint_one, ENNReal.toReal_div]
    cases b <;> norm_num [twoPointP]
  have helbo : elbo twoPointP (iwJoint twoPointP twoPointQ 1).fst =
      (3 / 8 : ℝ) * Real.log (2 / 3) + (5 / 8 : ℝ) * Real.log (6 / 5) := by
    rw [elbo_def, integral_fintype .of_finite]
    simp_rw [Fintype.sum_bool, smul_eq_mul, measureReal_def, fst_iwJoint_twoPoint_one, hw]
    norm_num
    ring
  refine ⟨iwElbo_twoPoint_two, ?_, helbo, ?_⟩
  · rw [klDiv_iwJoint_eq twoPointQ_ac_P .of_finite 1, iwElbo_twoPoint_two, measureReal_def,
      twoPointP_univ, ENNReal.toReal_one, Real.log_one, zero_sub]
    congr 1
    rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv]
    ring
  · rw [klDiv_fst_iwJoint_eq twoPointQ_ac_P .of_finite 1, helbo, measureReal_def, twoPointP_univ,
      ENNReal.toReal_one, Real.log_one, zero_sub]
    congr 1
    rw [show (3 / 2 : ℝ) = (2 / 3)⁻¹ by norm_num, show (5 / 6 : ℝ) = (6 / 5)⁻¹ by norm_num,
      Real.log_inv, Real.log_inv]
    ring

/-- The hypothesis `p ≪ q` is not needed: for `q = δ_false` and `p = δ_false + δ_true` on `Bool`,
`¬ p ≪ q`, yet `klDiv_iwJoint_eq` still gives `ENNReal.ofReal (Real.log 2)`. -/
example :
    let q : Measure Bool := Measure.dirac false
    let p : Measure Bool := Measure.dirac false + Measure.dirac true
    ¬ p ≪ q ∧
      klDiv (iwJoint p q 0) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin 0 ↦ q)) =
        ENNReal.ofReal (Real.log 2) := by
  intro q p
  have hp_univ : p Set.univ = 2 := by simp [p, one_add_one_eq_two]
  have hqp : q ≪ p := Measure.absolutelyContinuous_self_add _ _
  have hnot : ¬ p ≪ q := fun h ↦ by
    have h1 : p {true} = 0 := h (by simp [q])
    simp [p] at h1
  refine ⟨hnot, ?_⟩
  rw [klDiv_iwJoint_eq hqp .of_finite 0, iwElbo_one, elbo_def, measureReal_def, hp_univ]
  have hw : isWeight p q false = 1 := by
    rw [isWeight_def, Measure.rnDeriv_eq_measure_singleton_div (by simp [q]) (by simp [q])]
    simp [p, q]
  simp [q, hw]

/-- Sharpness of `q ≪ p`: for `q` uniform on `Bool` and `p = δ_true`, `q` is not absolutely
continuous with respect to `p`; at `n = 0`, `iwJoint p q 0` has mass `1/2` (not a probability
measure), `L_1 = (1/2) log 2 > 0 = log p(Z)`, and `klDiv_iwJoint_eq` fails. -/
example :
    let p : Measure Bool := Measure.dirac true
    ¬ twoPointQ ≪ p ∧ ¬ IsProbabilityMeasure (iwJoint p twoPointQ 0) ∧
      klDiv (iwJoint p twoPointQ 0)
          (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin 0 ↦ twoPointQ)) ≠
        ENNReal.ofReal (Real.log (p.real Set.univ) - iwElbo p twoPointQ 1) := by
  intro p
  have := twoPointQ_prob
  have hnot : ¬ twoPointQ ≪ p := fun h ↦ by
    have h0 : twoPointQ {false} = 0 := h (by simp [p])
    simp [twoPointQ] at h0
  have hw (b : Bool) : isWeight p twoPointQ b = if b then 2 else 0 := by
    have hq0 : twoPointQ {b} ≠ 0 := by cases b <;> simp [twoPointQ]
    rw [isWeight_def, Measure.rnDeriv_eq_measure_singleton_div hq0 (measure_ne_top _ _),
      ENNReal.toReal_div]
    cases b <;> norm_num [p, twoPointQ]
  have huniv : iwJoint p twoPointQ 0 Set.univ = 1 / 2 := by
    rw [iwJoint_univ]
    have hset : {y : Fin 1 → Bool | ∃ j, 0 < isWeight p twoPointQ (y j)} = {fun _ ↦ true} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.exists_fin_one, hw]
      refine ⟨fun hy ↦ funext fun i ↦ ?_, fun hy ↦ by rw [hy]; norm_num⟩
      rw [Fin.eq_zero i]
      by_contra h
      simp [h] at hy
    rw [hset, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp [twoPointQ]
  have hnotP : ¬ IsProbabilityMeasure (iwJoint p twoPointQ 0) := fun h ↦ by
    have h1 := h.measure_univ
    rw [huniv] at h1
    norm_num at h1
  have hL1 : iwElbo p twoPointQ 1 = (1 / 2 : ℝ) * Real.log 2 := by
    rw [iwElbo_one, elbo_def, integral_fintype .of_finite]
    simp only [Fintype.sum_bool, hw, measureReal_def, smul_eq_mul, ↓reduceIte, Bool.false_eq_true,
      Real.log_zero, mul_zero, add_zero]
    norm_num [twoPointQ]
  refine ⟨hnot, hnotP, fun heq ↦ hnotP ?_⟩
  have hrhs : ENNReal.ofReal (Real.log (p.real Set.univ) - iwElbo p twoPointQ 1) = 0 := by
    rw [hL1, ENNReal.ofReal_eq_zero, show p.real Set.univ = 1 by simp [p, measureReal_def],
      Real.log_one, zero_sub]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [hrhs, klDiv_eq_zero_iff] at heq
  rw [heq]
  infer_instance

/-- Sharpness of `IsFiniteMeasure p`: on `Unit` with `q = δ_()` and `p = ∞ • δ_()`, `q ≪ p` and
`log (dp/dq)` is `q`-integrable, yet `iwJoint p q 0 = 0` is not a probability measure. -/
example :
    let q : Measure Unit := Measure.dirac ()
    let p : Measure Unit := (∞ : ℝ≥0∞) • Measure.dirac ()
    q ≪ p ∧ Integrable (fun z ↦ Real.log (isWeight p q z)) q ∧
      ¬ IsProbabilityMeasure (iwJoint p q 0) := by
  intro q p
  have hqp : q ≪ p := Measure.absolutelyContinuous_of_le <|
    Measure.le_iff.2 fun s _ ↦ by by_cases h : () ∈ s <;> simp [p, q, h]
  have hrn : isWeight p q () = 0 := by
    have hp : p = q.withDensity fun _ ↦ (∞ : ℝ≥0∞) := by simp [p, q, withDensity_const]
    have hae : p.rnDeriv q =ᵐ[q] fun _ ↦ (∞ : ℝ≥0∞) :=
      hp ▸ Measure.rnDeriv_withDensity q measurable_const
    have hval : p.rnDeriv q () = ∞ :=
      (ae_dirac_iff (a := ()) (p := fun z ↦ p.rnDeriv q z = ∞) MeasurableSet.of_discrete).1 hae
    simp [isWeight_def, hval]
  have h0 : iwJoint p q 0 = 0 := by rw [iwJoint_def]; simp [hrn]
  exact ⟨hqp, .of_finite, fun h ↦ by simpa [h0] using h.measure_univ⟩

end Examples

end MeasureTheory.Measure
