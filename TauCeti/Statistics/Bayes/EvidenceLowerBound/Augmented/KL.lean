/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Augmented.Basic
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
  `MeasureTheory.Measure.iwElbo_le_elbo_fst_iwJoint`): for any model and probability proposal
  with integrable log-weight,

    `KL(iwJoint p q n ‖ ρ_n ⊗ qⁿ) = ENNReal.ofReal (elbo p ρ_n - L_(n+1))`.

  The inequality `L_(n+1) ≤ elbo p ρ_n` holds even without log-integrability.
* **The first gap and the augmented divergence** (Domke–Sheldon, Theorems 1 and 2): for finite
  `p`, a probability measure `q ≪ p` and integrable log-weight, the selected marginal is a
  probability measure and the evidence lower bound identity applies to it. Thus

    `elbo p ρ_n + KL(ρ_n ‖ posterior) = log p(Z)`,

    `KL(iwJoint p q n ‖ posterior ⊗ qⁿ) = ENNReal.ofReal (log p(Z) - L_(n+1))`.

Neither identity needs the proposal to dominate the model. At the end of the file, a
two-point model gives explicit values for both gaps. Further examples distinguish the
σ-finiteness condition on the model for normalization of the joint proposal from the
finiteness condition in the relative-entropy identity.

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

/-! ### The selected marginal -/

/-- On the selected marginal the log density relative to that marginal is the difference of
the two log densities relative to the proposal, even if the model is not σ-finite. -/
private theorem llr_fst_iwJoint_ae_eq_sub (p q : Measure Z) [IsFiniteMeasure q] (n : ℕ) :
    llr p (iwJoint p q n).fst =ᵐ[(iwJoint p q n).fst]
      llr p q - llr (iwJoint p q n).fst q := by
  set ρ := (iwJoint p q n).fst
  have hρq := fst_iwJoint_absolutelyContinuous_right p q n
  have hpos := ae_isWeight_pos_fst_iwJoint p q n
  by_cases hd : p.HaveLebesgueDecomposition q
  swap
  · filter_upwards [hpos] with z hz
    simp [isWeight_def, Measure.rnDeriv_of_not_haveLebesgueDecomposition hd] at hz
  -- Remove the singular part and the infinite values of the density. Neither can be selected.
  let A := {z | p.rnDeriv q z ≠ ∞}
  have hA : MeasurableSet A := (measurable_rnDeriv p q (measurableSet_singleton ∞)).compl
  let M := q.withDensity (p.rnDeriv q)
  let P := q.withDensity fun z ↦ ENNReal.ofReal (isWeight p q z)
  have hMP : M.restrict A = P := by
    rw [show M = q.withDensity (p.rnDeriv q) from rfl, restrict_withDensity hA,
      ← withDensity_indicator hA]
    refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : p.rnDeriv q z = ∞
    · simp [Set.indicator_of_notMem (show z ∉ A by simp [A, hz]), isWeight_def, hz]
    · simp only [Set.indicator_of_mem (show z ∈ A from hz), isWeight_def, ENNReal.ofReal_toReal hz]
  have hs : M.restrict Aᶜ ⟂ₘ ρ := by
    refine ⟨A, hA, by rw [Measure.restrict_apply hA]; simp, measure_eq_zero_iff_ae_notMem.2 ?_⟩
    filter_upwards [hpos] with z hz
    exact Set.notMem_compl_iff.2 (show p.rnDeriv q z ≠ ∞ from
      fun he ↦ by simp [isWeight_def, he] at hz)
  have hρP : ρ ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hPs ↦ ?_
    rw [show P = q.withDensity _ from rfl, withDensity_apply_eq_zero (by fun_prop)] at hPs
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hpos, (measure_eq_zero_iff_ae_notMem.1 (hρq hPs))] with z hz h
    exact fun hzs ↦ h ⟨(ENNReal.ofReal_pos.2 hz).ne', hzs⟩
  have hsing := (Measure.mutuallySingular_singularPart p q).mono_ac
    (Measure.AbsolutelyContinuous.refl _) hρq
  have he : P.rnDeriv ρ =ᵐ[ρ] p.rnDeriv ρ := by
    refine Measure.eq_rnDeriv (measurable_rnDeriv P ρ)
      ((hsing.add_left hs).add_left (Measure.mutuallySingular_singularPart P ρ)) ?_
    rw [add_assoc, Measure.singularPart_add_rnDeriv, add_assoc, ← hMP,
      Measure.restrict_compl_add_restrict hA, Measure.singularPart_add_rnDeriv]
  have hPq := Measure.rnDeriv_withDensity q
    (show Measurable (fun z ↦ ENNReal.ofReal (isWeight p q z)) by fun_prop)
  filter_upwards [he, hρq.ae_le hPq, TauCeti.llr_ae_eq_llr_sub_llr hρP hρq] with z hz hw hl
  simp only [llr_def, Pi.sub_apply, ← hz] at hl ⊢
  rwa [hw, ENNReal.toReal_ofReal (isWeight_nonneg _ _ _), isWeight_def] at hl

/-- For finite `q`, integrability of the log-weight passes to the selected marginal. -/
theorem integrable_log_isWeight_fst_iwJoint [IsFiniteMeasure q]
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    Integrable (fun z ↦ Real.log (isWeight p (iwJoint p q n).fst z)) (iwJoint p q n).fst := by
  have hle := fst_iwJoint_le_smul p q n
  have hi := (klDiv_ne_top_iff.1 (TauCeti.klDiv_ne_top_of_le_smul hle)).2
  rw [log_isWeight_eq_llr] at hlog ⊢
  exact (integrable_congr (llr_fst_iwJoint_ae_eq_sub p q n)).2
    ((hlog.smul_measure_nnreal.mono_measure hle).sub hi)

/-! ### The second gap -/

/-- For any finite proposal, the relative entropy from the product of the selected marginal
and the unused proposal coordinates is finite. -/
theorem klDiv_iwJoint_fst_prod_ne_top (p q : Measure Z) [IsFiniteMeasure q] (n : ℕ) :
    klDiv (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q)) ≠ ∞ := by
  set ρ := (iwJoint p q n).fst
  set qn := Measure.pi fun _ : Fin n ↦ q
  set Q := q.prod qn
  have hρq : ρ ≪ q := fst_iwJoint_absolutelyContinuous_right p q n
  have hρ_eq : ρ.prod qn = Q.withDensity fun x ↦ ENNReal.ofReal (isWeight ρ q x.fst) :=
    fst_iwJoint_prod_eq_withDensity p q n
  have hP_Q : iwJoint p q n ≪ Q := Measure.absolutelyContinuous_of_le_smul (iwJoint_le_smul p q n)
  have hf := (MeasurePreserving.mk measurable_fst
    (rfl : (iwJoint p q n).map Prod.fst = ρ)).quasiMeasurePreserving
  have hP_ac : iwJoint p q n ≪ ρ.prod qn := by
    rw [hρ_eq]
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [withDensity_apply_eq_zero (by fun_prop)] at hs
    rw [measure_eq_zero_iff_ae_notMem]
    have hw := hρq.ae_le (ofReal_isWeight_ae_eq (p := ρ) (q := q))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hP_Q hs), hf.ae hw,
      hf.ae (Measure.rnDeriv_pos hρq)] with x hx he hp
    exact fun hxs ↦ hx ⟨ne_of_eq_of_ne he hp.ne', hxs⟩
  refine klDiv_ne_top hP_ac ?_
  rw [← integrable_neg_iff, integrable_congr (neg_llr hP_ac)]
  apply (TauCeti.integrable_llr_iff_of_klDiv_ne_top hP_ac
    (TauCeti.klDiv_ne_top_of_le_smul (iwJoint_le_smul p q n))).2
  have hi := (klDiv_ne_top_iff.1
    (TauCeti.klDiv_ne_top_of_le_smul (fst_iwJoint_le_smul p q n))).2
  have hi' : Integrable (fun x ↦ llr ρ q x.fst) (iwJoint p q n) :=
    (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable
      measurable_fst.aemeasurable).1 hi
  refine hi'.congr ?_
  rw [hρ_eq, llr_def, llr_def]
  have hr := Measure.rnDeriv_withDensity Q
    (show Measurable (fun x ↦ ENNReal.ofReal (isWeight ρ q x.fst)) by fun_prop)
  filter_upwards [hP_Q.ae_le hr] with x hx
  rw [hx, ENNReal.toReal_ofReal (isWeight_nonneg _ _ _), isWeight_def]

/-- The log-likelihood ratio of the joint law with respect to the product of its first
marginal and the unused proposal coordinates, almost everywhere under the joint law. -/
theorem llr_iwJoint_fst_prod (p q : Measure Z) [IsFiniteMeasure q] (n : ℕ) :
    llr (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q)) =ᵐ[
        iwJoint p q n]
      fun x ↦ llr p (iwJoint p q n).fst x.fst -
        Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))) := by
  set ρ := (iwJoint p q n).fst
  set qn := Measure.pi fun _ : Fin n ↦ q
  set Q := q.prod qn
  have hρ_eq : ρ.prod qn = Q.withDensity fun x ↦ ENNReal.ofReal (isWeight ρ q x.fst) :=
    fst_iwJoint_prod_eq_withDensity p q n
  have hP_ac : iwJoint p q n ≪ ρ.prod qn :=
    (klDiv_ne_top_iff.1 (klDiv_iwJoint_fst_prod_ne_top p q n)).1
  have hf := (MeasurePreserving.mk measurable_fst
    (rfl : (iwJoint p q n).map Prod.fst = ρ)).quasiMeasurePreserving
  have hllr_dens : llr (iwJoint p q n) (ρ.prod qn) =ᵐ[iwJoint p q n]
      fun x ↦ Real.log (isWeight p q x.fst /
          ((n + 1 : ℝ)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i)))) -
        Real.log (isWeight ρ q x.fst) := by
    rw [iwJoint_def, hρ_eq] at hP_ac ⊢
    exact TauCeti.llr_withDensity_ofReal_ae_eq (by fun_prop) (by fun_prop) hP_ac
  filter_upwards [hllr_dens, hf.ae (llr_fst_iwJoint_ae_eq_sub p q n),
    hf.ae (ae_isWeight_pos_fst_iwJoint p q n)] with x h1 h2 hx
  rw [Pi.sub_apply] at h2
  have hR_pos : 0 < ((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i)) :=
    mul_pos (by positivity)
      (add_pos_of_pos_of_nonneg hx (sum_nonneg fun _ _ ↦ isWeight_nonneg p q _))
  rw [h1, h2, Real.log_div hx.ne' hR_pos.ne', ← log_isWeight_eq_llr, ← log_isWeight_eq_llr]
  ring

/-- The real second-gap identity only needs the log of the average weight to be integrable
under the joint law. -/
theorem iwElbo_add_toReal_klDiv_eq_elbo_fst_iwJoint [IsProbabilityMeasure q] {n : ℕ}
    (havg : Integrable (fun x : Z × (Fin n → Z) ↦
      Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))))
        (iwJoint p q n)) :
    iwElbo p q (n + 1) +
        (klDiv (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q))).toReal =
      elbo p (iwJoint p q n).fst := by
  have hfin := klDiv_iwJoint_fst_prod_ne_top p q n
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.1 hfin
  have he := llr_iwJoint_fst_prod p q n
  have hint : Integrable (fun x ↦ llr p (iwJoint p q n).fst x.fst) (iwJoint p q n) := by
    refine (hi.add havg).congr ?_
    filter_upwards [he] with x hx
    simp only [Pi.add_apply, hx, sub_add_cancel]
  rw [toReal_klDiv_of_measure_eq hac (by
    rw [← Measure.fst_univ (ρ := Measure.prod _ _), Measure.fst_prod, Measure.fst_univ]),
    integral_congr_ae he, integral_sub hint havg, integral_log_inv_mul_add_sum_isWeight_iwJoint,
    add_sub_cancel,
    ← integral_map measurable_fst.aemeasurable (measurable_llr _ _).aestronglyMeasurable,
    ← Measure.fst, ← elbo_eq_integral_llr]

/-- **Domke–Sheldon, Theorem 2.** The importance-weighted bound is at most the evidence lower
bound of the selected marginal. This holds even when the joint measure has mass below one. -/
theorem iwElbo_le_elbo_fst_iwJoint (p q : Measure Z) [IsProbabilityMeasure q] (n : ℕ) :
    iwElbo p q (n + 1) ≤ elbo p (iwJoint p q n).fst := by
  by_cases hi : Integrable (fun x : Z × (Fin n → Z) ↦
      Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.fst + ∑ i, isWeight p q (x.snd i))))
        (iwJoint p q n)
  · exact le_of_le_of_eq (le_add_of_nonneg_right ENNReal.toReal_nonneg)
      (iwElbo_add_toReal_klDiv_eq_elbo_fst_iwJoint hi)
  have hfin := klDiv_iwJoint_fst_prod_ne_top p q n
  have hj := (klDiv_ne_top_iff.1 hfin).2
  rw [← integral_log_inv_mul_add_sum_isWeight_iwJoint, integral_undef hi, elbo_eq_integral_llr,
    Measure.fst, integral_map measurable_fst.aemeasurable (measurable_llr _ _).aestronglyMeasurable]
  refine (integral_undef ?_).ge
  intro h
  apply hi
  refine (h.sub hj).congr ?_
  filter_upwards [llr_iwJoint_fst_prod p q n] with x hx
  simp only [Pi.sub_apply, hx]
  rw [← Measure.fst, sub_sub_cancel]

/-- **The second gap.** For a probability proposal with integrable log-weight, the relative
entropy from the product of the selected marginal and the unused proposal coordinates is
the difference between the selected marginal's evidence bound and `L_(n+1)`. -/
theorem klDiv_iwJoint_fst_prod_eq [IsProbabilityMeasure q]
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n) ((iwJoint p q n).fst.prod (Measure.pi fun _ : Fin n ↦ q)) =
      ENNReal.ofReal (elbo p (iwJoint p q n).fst - iwElbo p q (n + 1)) := by
  have hint := (hlog.log_inv_mul_add_sum_isWeight n).smul_measure_nnreal.mono_measure
    (iwJoint_le_smul p q n)
  have hfin := klDiv_iwJoint_fst_prod_ne_top p q n
  rw [← iwElbo_add_toReal_klDiv_eq_elbo_fst_iwJoint hint, add_sub_cancel_left,
    ENNReal.ofReal_toReal hfin]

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
  exact TauCeti.klDiv_eq_klDiv_fst_add_klDiv_prod

/-- **The first gap**: the evidence lower bound of the selected sample `(iwJoint p q n).fst` plus
its relative entropy from the posterior is the log-evidence `log p(Z)`. -/
theorem elbo_fst_iwJoint_add_toReal_klDiv_eq_log [IsFiniteMeasure p] [IsProbabilityMeasure q]
    (hqp : q ≪ p) (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    elbo p (iwJoint p q n).fst + (klDiv (iwJoint p q n).fst ((p Set.univ)⁻¹ • p)).toReal =
      Real.log (p.real Set.univ) := by
  have := isProbabilityMeasure_iwJoint (n := n) hqp
  exact elbo_add_toReal_klDiv_eq_log (fst_iwJoint_absolutelyContinuous_left p q n)
    (integrable_log_isWeight_fst_iwJoint hlog n)

/-- The evidence lower bound of the selected sample `(iwJoint p q n).fst` lies below the
log-evidence `log p(Z)`. -/
theorem elbo_fst_iwJoint_le_log [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    elbo p (iwJoint p q n).fst ≤ Real.log (p.real Set.univ) := by
  have := isProbabilityMeasure_iwJoint (n := n) hqp
  exact elbo_le_log (fst_iwJoint_absolutelyContinuous_left p q n)
    (integrable_log_isWeight_fst_iwJoint hlog n)

/-- The extended-real form of the first gap: `KL(ρ_n ‖ posterior) = ofReal (log p(Z) - elbo p ρ_n)`.
-/
theorem klDiv_fst_iwJoint_eq [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n).fst ((p Set.univ)⁻¹ • p) =
      ENNReal.ofReal (Real.log (p.real Set.univ) - elbo p (iwJoint p q n).fst) := by
  have := isProbabilityMeasure_iwJoint (n := n) hqp
  exact klDiv_inv_smul_eq_ofReal_log_sub_elbo (fst_iwJoint_absolutelyContinuous_left p q n)
    (integrable_log_isWeight_fst_iwJoint hlog n)

/-- **The gap is a relative entropy** (Domke–Sheldon, Theorem 1, eq. (7)). For a finite model `p`
and a probability measure `q ≪ p` with `log (dp/dq)` integrable under `q`, the relative entropy of
the augmented proposal `iwJoint p q n` from the augmented posterior `((p Z)⁻¹ • p) ⊗ qⁿ` is
`ENNReal.ofReal (log p(Z) - L_(n+1))`. The proposal `q` need not dominate `p`. -/
theorem klDiv_iwJoint_eq [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin n ↦ q)) =
      ENNReal.ofReal (Real.log (p.real Set.univ) - iwElbo p q (n + 1)) := by
  rw [klDiv_iwJoint_eq_add, klDiv_fst_iwJoint_eq hqp hlog n, klDiv_iwJoint_fst_prod_eq hlog n,
    ← ENNReal.ofReal_add (sub_nonneg.2 (elbo_fst_iwJoint_le_log hqp hlog n))
      (sub_nonneg.2 (iwElbo_le_elbo_fst_iwJoint p q n)),
    sub_add_sub_cancel]

/-- Finiteness of the augmented relative entropy only needs integrability of the log-weight,
even when `q` charges sets of model measure zero. -/
theorem klDiv_iwJoint_ne_top [IsFiniteMeasure p] [IsProbabilityMeasure q]
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin n ↦ q)) ≠ ∞ := by
  rw [klDiv_iwJoint_eq_add]
  refine ENNReal.add_ne_top.2 ⟨?_, klDiv_iwJoint_fst_prod_ne_top p q n⟩
  exact klDiv_inv_smul_ne_top (fst_iwJoint_absolutelyContinuous_left p q n)
    (log_isWeight_eq_llr p _ ▸ integrable_log_isWeight_fst_iwJoint hlog n)

/-- The real-valued form of `MeasureTheory.Measure.klDiv_iwJoint_eq`: the relative entropy of
`iwJoint p q n` from the augmented posterior equals `log p(Z) - L_(n+1)`. -/
theorem toReal_klDiv_iwJoint_eq [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    (klDiv (iwJoint p q n) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin n ↦ q))).toReal =
      Real.log (p.real Set.univ) - iwElbo p q (n + 1) := by
  rw [klDiv_iwJoint_eq hqp hlog n,
    ENNReal.toReal_ofReal (sub_nonneg.2 <|
      (iwElbo_le_elbo_fst_iwJoint p q n).trans (elbo_fst_iwJoint_le_log hqp hlog n))]

/-- The relative entropy of the selected sample `(iwJoint p q n).fst` from the posterior is at most
`ENNReal.ofReal (log p(Z) - L_(n+1))`. -/
theorem klDiv_fst_iwJoint_le [IsFiniteMeasure p] [IsProbabilityMeasure q] (hqp : q ≪ p)
    (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    klDiv (iwJoint p q n).fst ((p Set.univ)⁻¹ • p) ≤
      ENNReal.ofReal (Real.log (p.real Set.univ) - iwElbo p q (n + 1)) := by
  rw [← klDiv_iwJoint_eq hqp hlog n, klDiv_iwJoint_eq_add]
  exact le_self_add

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
  have := isProbabilityMeasure_iwJoint (n := 1) twoPointQ_ac_P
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

/-- The model needs σ-finiteness for the joint probability conclusion. Taking
`q = δ_()` and `p = ∞ • δ_()` on `Unit` makes the augmented measure zero. -/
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

/-- With the counting model on `ℕ` and one deterministic proposal, selection succeeds
almost surely, yet the normalized model vanishes. The augmented divergence is infinite,
whereas the expression involving the real evidence gap is finite. -/
example :
    let q : Measure ℕ := Measure.dirac 0
    let p : Measure ℕ := Measure.count
    q ≪ p ∧ Integrable (fun z ↦ Real.log (isWeight p q z)) q ∧
      IsProbabilityMeasure (iwJoint p q 0) ∧
      klDiv (iwJoint p q 0) (((p Set.univ)⁻¹ • p).prod (Measure.pi fun _ : Fin 0 ↦ q)) ≠
        ENNReal.ofReal (Real.log (p.real Set.univ) - iwElbo p q 1) := by
  intro q p
  have hqp : q ≪ p := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [Measure.count_eq_zero_iff] at hs
    simp [hs]
  have hj := isProbabilityMeasure_iwJoint (n := 0) hqp
  refine ⟨hqp, integrable_dirac (by finiteness), hj, ?_⟩
  have hp : p Set.univ = ∞ := Measure.count_apply_infinite Set.infinite_univ
  rw [hp, ENNReal.inv_top, zero_smul, Measure.zero_prod, klDiv_zero_right]
  exact ENNReal.ofReal_ne_top.symm

end Examples

end MeasureTheory.Measure
