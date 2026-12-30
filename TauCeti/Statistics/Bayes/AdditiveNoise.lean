/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Posterior
-- Compare the canonical conditional kernels of equal joint measures.
import all Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Statistics.Bayes.Posterior
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Prod.SkewTranslation
import TauCeti.MeasureTheory.Group.Prod.Translation
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Kernel.Posterior
import TauCeti.Probability.Kernel.Randomization

/-!
# Bayes' theorem for additive noise

Consider `y = G u + η` under the product measure `μ₀.prod (ν.withDensity ρ)`, with a measurable
observation map `G : X → E` into an additive commutative group and a right-invariant s-finite
measure `ν` on `E`. Assume measurable subtraction and a `ν`-a.e. measurable noise weight `ρ`.
For probability factors, `u` and `η` are independent.
Suppose the potential `Φ` matches the noise model:
`exp(-Φ(u; y)) = c(y) ρ(y - G u)` for each `y` and almost every `u`. The factor `c(y)` is positive
and finite
when `μ₀ ≠ 0`, and the joint law of `(u, y)` is `μ₀.prod ν` weighted by
`ρ(y - G u)`. Writing `p(y) = ∫ ρ(y - G u) dμ₀(u)`:

* the evidence is `Z(y) = c(y) p(y)`, positive for every `y` when `μ₀ ≠ 0` and `G` and `ρ` are
  measurable; for a finite prior and integrable `ρ` it is finite for `ν`-almost every `y`, and
  for every `y` when `ρ` is bounded;
* the law of `y` is `ν` weighted by `p` (`MeasureTheory.Measure.map_add_prod_withDensity`, for an
  s-finite prior);
* the posterior is `μʸ = p(y)⁻¹ ρ(y - G ·) μ₀`, whatever the factor `c`; for an s-finite prior and
  measurable `G` and `ρ`, `y ↦ μʸ(A)` is measurable; and for a finite prior and an almost
  everywhere measurable `ρ` of finite integral the rectangle integral identity holds:
  the joint law of `(u, y)` gives `A × B` the mass `∫_B μʸ(A) d(law of y)`.

The finiteness of `Z(y)` holds only almost everywhere in general, since `Z(y) / c(y)` is the
density of the law of `y`.

## Main results

* `TauCeti.evidence_eq_mul_lintegral_of_likelihood_eq`,
  `TauCeti.evidence_ne_top_iff_of_likelihood_eq`, `TauCeti.evidence_pos`,
  `TauCeti.ae_evidence_ne_top_of_likelihood_eq`, `TauCeti.evidence_ne_top_of_likelihood_eq`:
  the evidence `c(y) p(y)` and its positivity and finiteness.
* `TauCeti.bayesPosterior_eq_smul_withDensity_of_likelihood_eq`,
  `TauCeti.bayesPosterior_apply_of_likelihood_eq`,
  `TauCeti.bayesPosterior_apply_of_likelihood_eq'`: the posterior `p(y)⁻¹ ρ(y - G ·) μ₀`.
* `TauCeti.measurable_bayesPosterior_apply_of_likelihood_eq`,
  `TauCeti.setLIntegral_bayesPosterior_of_likelihood_eq`: the rectangle identity gives a
  disintegration for a finite prior and measurable `G` and `ρ` with finite noise integral.
* `TauCeti.bayes_additiveNoise`: **Bayes' theorem for additive noise**.
* `TauCeti.bayesPosterior_ae_eq_condDistrib_additiveNoise`,
  `TauCeti.bayesPosterior_ae_eq_posterior_additiveNoise`: agreement with Mathlib’s conditional
  distribution and posterior under the data law for nonempty standard Borel unknowns.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  (2.26), p. 471, and Theorem 6.31, p. 544.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Springer, 2015, Theorem 6.6 and
  Lemma 6.7, p. 100.
-/

public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti

section AdditiveNoise

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
  {μ₀ : Measure X} {Φ : X → E → ℝ}
variable {G : X → E} {ρ : E → ℝ≥0∞} {ν : Measure E} [SFinite ν]

variable [AddGroup E] [MeasurableSub₂ E] [ν.IsAddRightInvariant] in
/-- **The evidence is finite almost everywhere.** If the likelihood is `c(y) ρ(y - G u)` for almost
every `y` and almost every `u`, with `G` and `ρ` a.e. measurable and `ρ` of finite integral for `ν`,
the evidence of a finite prior is finite for `ν`-almost every `y`. -/
theorem ae_evidence_ne_top_of_likelihood_eq [IsFiniteMeasure μ₀] (hG : AEMeasurable G μ₀)
    (hρ : AEMeasurable ρ ν) (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) {c : E → ℝ≥0∞}
    (hΦρ : ∀ᵐ y ∂ν, ∀ᵐ u ∂μ₀, likelihood Φ y u = c y * ρ (y - G u)) :
    ∀ᵐ y ∂ν, evidence μ₀ Φ y ≠ ∞ := by
  filter_upwards [ae_lintegral_sub_ne_top hG hρ hρ₁, hΦρ] with y hy hmatch
  exact (evidence_ne_top_iff_of_likelihood_eq hmatch).2 hy

variable [AddCommGroup E] [MeasurableSub₂ E] [ν.IsAddRightInvariant]

/-- **Rectangle integral identity.** For an s-finite prior and a.e. measurable `G` and `ρ`,
suppose the data density is finite `ν`-a.e. and the likelihood matches `c(y) ρ(y - G u)`
for almost every observation under the data law and almost every unknown under the prior.
Then the joint law gives `A × B` the mass `∫_B μʸ(A) d(law of y)`. -/
theorem setLIntegral_bayesPosterior_of_likelihood_eq [SFinite μ₀] (hG : AEMeasurable G μ₀)
    (hρ : AEMeasurable ρ ν) (hfin : ∀ᵐ y ∂ν, ∫⁻ u, ρ (y - G u) ∂μ₀ ≠ ∞) {c : E → ℝ≥0∞}
    (hΦρ : ∀ᵐ y ∂(μ₀.prod (ν.withDensity ρ)).map (fun p ↦ G p.1 + p.2),
      ∀ᵐ u ∂μ₀, likelihood Φ y u = c y * ρ (y - G u))
    (A : Set X) (B : Set E) :
    ∫⁻ y in B, bayesPosterior μ₀ Φ y A ∂((μ₀.prod (ν.withDensity ρ)).map fun p ↦ G p.1 + p.2) =
      (μ₀.prod (ν.withDensity ρ)).map (fun p ↦ (p.1, G p.1 + p.2)) (A ×ˢ B) := by
  have hh := hρ.comp_sub_comp_fst μ₀ hG
  rw [lintegral_congr_ae (ae_restrict_of_ae
    (hΦρ.mono fun y hy ↦ bayesPosterior_apply_of_likelihood_eq' hy A))]
  simp_rw [add_comm (G _)]
  rw [map_add_prod_withDensity μ₀ hG hρ, map_skew_add_prod_withDensity μ₀ hG hρ,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀' ν B
      hh.lintegral_prod_left'.restrict _ (ae_restrict_of_ae (hfin.mono fun y hy ↦ hy.lt_top)),
    withDensity_apply' _ (A ×ˢ B), setLIntegral_prod_symm _ hh.restrict]
  refine lintegral_congr_ae (ae_restrict_of_ae (hfin.mono fun y hy ↦ ?_))
  dsimp only
  rw [Pi.mul_apply]
  exact ENNReal.mul_inv_cancel_left'
    (fun h0 ↦ le_antisymm ((setLIntegral_le_lintegral A _).trans_eq h0) zero_le)
    (fun ht ↦ (hy ht).elim)

end AdditiveNoise

/-- **Bayes' theorem for additive noise.** Consider `y = G u + η` under
`μ₀.prod (ν.withDensity ρ)`, where `G` and `ρ` are measurable and `ρ` has finite integral with
respect to a right-invariant s-finite measure `ν`.
Suppose `exp(-Φ(u; y)) = c(y) ρ(y - G u)` for each `y` and almost every
`u`. For a nonzero finite prior, the evidence is
positive for every `y` and finite for `ν`-almost every `y`, and for every `y` when `ρ` is bounded;
the law of `y` has density `∫ ρ(y - G u) dμ₀(u)` with respect to `ν`; and the posterior kernel
disintegrates the joint law of `(u, y)`. -/
theorem bayes_additiveNoise {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [AddCommGroup E]
    [MeasurableSub₂ E] {ν : Measure E} [SFinite ν] [ν.IsAddRightInvariant]
    (μ₀ : Measure X) [IsFiniteMeasure μ₀] [NeZero μ₀] (G : X → E) (hG : Measurable G)
    (ρ : E → ℝ≥0∞) (hρ : Measurable ρ) (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) (Φ : X → E → ℝ)
    (c : E → ℝ≥0∞) (hΦρ : ∀ y, ∀ᵐ u ∂μ₀, likelihood Φ y u = c y * ρ (y - G u)) :
    (∀ y, 0 < evidence μ₀ Φ y) ∧
      (∀ᵐ y ∂ν, evidence μ₀ Φ y ≠ ∞) ∧
      ((∃ M : ℝ≥0, ∀ z, ρ z ≤ M) → ∀ y, evidence μ₀ Φ y ≠ ∞) ∧
      ((μ₀.prod (ν.withDensity ρ)).map (fun p ↦ G p.1 + p.2) =
        ν.withDensity (fun y ↦ ∫⁻ u, ρ (y - G u) ∂μ₀)) ∧
      ∀ (A : Set X) (B : Set E),
        Measurable (fun y ↦ bayesPosterior μ₀ Φ y A) ∧
        (μ₀.prod (ν.withDensity ρ)).map (fun p ↦ (p.1, G p.1 + p.2)) (A ×ˢ B) =
          ∫⁻ y in B, bayesPosterior μ₀ Φ y A
            ∂((μ₀.prod (ν.withDensity ρ)).map (fun p ↦ G p.1 + p.2)) :=
  ⟨fun y ↦ evidence_pos (NeZero.ne μ₀)
      (((hρ.comp (measurable_const.sub hG)).aemeasurable.const_mul (c y)).congr
        (Filter.EventuallyEq.symm (hΦρ y))),
    ae_evidence_ne_top_of_likelihood_eq hG.aemeasurable hρ.aemeasurable hρ₁ (ae_of_all _ hΦρ),
    fun ⟨_, hM⟩ y ↦ evidence_ne_top_of_likelihood_eq (hΦρ y) ENNReal.coe_ne_top
      (ae_of_all _ fun _ ↦ hM _),
    by simp_rw [add_comm (G _)]; exact map_add_prod_withDensity μ₀ hG.aemeasurable hρ.aemeasurable,
    fun A B ↦ ⟨measurable_bayesPosterior_apply_of_likelihood_eq
      (w := fun p ↦ ρ (p.2 - G p.1)) (hρ.comp (measurable_snd.sub (hG.comp measurable_fst)))
      hΦρ A,
      (setLIntegral_bayesPosterior_of_likelihood_eq hG.aemeasurable
        hρ.aemeasurable (ae_lintegral_sub_ne_top hG.aemeasurable hρ.aemeasurable hρ₁)
        (ae_of_all _ hΦρ) A B).symm⟩⟩

section StandardBorel

open ProbabilityTheory

variable {X E : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace E] [AddCommGroup E] [MeasurableSub₂ E]
  {ν : Measure E} [SFinite ν] [ν.IsAddRightInvariant] {μ₀ : Measure X} [IsFiniteMeasure μ₀]
  {G : X → E} {ρ : E → ℝ≥0∞} {Φ : X → E → ℝ} {c : E → ℝ≥0∞}

/-- Under the data law, the additive-noise posterior agrees almost everywhere with Mathlib's
posterior for the kernel sending `u` to the law of `G u + η`. -/
theorem bayesPosterior_ae_eq_posterior_additiveNoise (hG : Measurable G) (hρ : AEMeasurable ρ ν)
    (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞)
    (hΦρ : ∀ᵐ y ∂(μ₀.prod (ν.withDensity ρ)).map (fun p ↦ G p.1 + p.2),
      ∀ᵐ u ∂μ₀, likelihood Φ y u = c y * ρ (y - G u)) :
    letI := isFiniteMeasure_withDensity hρ₁
    bayesPosterior μ₀ Φ =ᵐ[(μ₀.prod (ν.withDensity ρ)).map fun p ↦ G p.1 + p.2]
      posterior ((Kernel.id ×ₖ Kernel.const X (ν.withDensity ρ)).map
        (fun p ↦ G p.1 + p.2)) μ₀ := by
  have := isFiniteMeasure_withDensity hρ₁
  have : MeasurableAdd₂ E := measurableAdd₂_of_measurableSub₂
  have hm : Measurable fun p : X × E ↦ G p.1 + p.2 := (hG.comp measurable_fst).add measurable_snd
  let κ := (Kernel.id ×ₖ Kernel.const X (ν.withDensity ρ)).map (fun p ↦ G p.1 + p.2)
  let ℓ := fun u y ↦ ρ (y - G u)
  have hℓ : AEMeasurable (Function.uncurry ℓ) (μ₀.prod ν) :=
    hρ.comp_sub_comp_fst μ₀ hG.aemeasurable
  have hκ : ∀ᵐ u ∂μ₀, κ u = ν.withDensity (ℓ u) := by
    refine ae_of_all _ fun u ↦ ?_
    unfold κ
    rw [Kernel.map_id_prod_const_apply _ _ hm u]
    simp only [add_comm (G u), map_add_right_withDensity, ℓ]
  have h := posterior_ae_eq_smul_withDensity hℓ hκ
  rw [Measure.bind_eq_withDensity_of_ae_eq μ₀ ν hℓ hκ,
    ← map_add_prod_withDensity μ₀ hG.aemeasurable hρ] at h
  simp_rw [add_comm _ (G _)] at h
  filter_upwards [h, hΦρ] with y hy hmatch
  rw [bayesPosterior_eq_smul_withDensity_of_likelihood_eq hmatch, hy.2.2,
    withDensity_apply _ .univ, restrict_univ]

/-- Under the data law, the additive-noise posterior agrees almost everywhere with the
conditional distribution of the unknown given the observation. -/
theorem bayesPosterior_ae_eq_condDistrib_additiveNoise (hG : AEMeasurable G μ₀)
    (hρ : AEMeasurable ρ ν)
    (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞)
    (hΦρ : ∀ᵐ y ∂(μ₀.prod (ν.withDensity ρ)).map (fun p ↦ G p.1 + p.2),
      ∀ᵐ u ∂μ₀, likelihood Φ y u = c y * ρ (y - G u)) :
    letI := isFiniteMeasure_withDensity hρ₁
    bayesPosterior μ₀ Φ =ᵐ[(μ₀.prod (ν.withDensity ρ)).map fun p ↦ G p.1 + p.2]
      condDistrib Prod.fst (fun p ↦ G p.1 + p.2) (μ₀.prod (ν.withDensity ρ)) := by
  have := isFiniteMeasure_withDensity hρ₁
  have : MeasurableAdd₂ E := measurableAdd₂_of_measurableSub₂
  let F := hG.mk G
  have hobs : (fun p : X × E ↦ G p.1 + p.2) =ᵐ[μ₀.prod (ν.withDensity ρ)]
      (fun p ↦ F p.1 + p.2) := by
    filter_upwards [quasiMeasurePreserving_fst.ae hG.ae_eq_mk] with p hp
    exact congrArg (· + p.2) hp
  rw [condDistrib_congr_right hobs, Measure.map_congr hobs]
  rw [Measure.map_congr hobs] at hΦρ
  have hm : Measurable fun p : X × E ↦ F p.1 + p.2 :=
    (hG.measurable_mk.comp measurable_fst).add measurable_snd
  have hjoint := Kernel.map_prod_eq_compProd_of_map (μ := μ₀)
    ((Kernel.id ×ₖ Kernel.const X (ν.withDensity ρ)).map (fun p ↦ F p.1 + p.2))
    (ν.withDensity ρ) (fun u z ↦ F u + z) hm
    (fun u ↦ (Kernel.map_id_prod_const_apply _ _ hm u).symm)
  have hswap : (μ₀.prod (ν.withDensity ρ)).map (fun p ↦ (F p.1 + p.2, p.1)) =
      (μ₀ ⊗ₘ ((Kernel.id ×ₖ Kernel.const X (ν.withDensity ρ)).map
        (fun p ↦ F p.1 + p.2))).map Prod.swap := by
    rw [← hjoint, map_map measurable_swap (measurable_fst.prodMk hm)]
    simp only [Function.comp_def, Prod.swap_prod_mk]
  simp only [condDistrib, hswap]
  rw [← posterior]
  apply bayesPosterior_ae_eq_posterior_additiveNoise hG.measurable_mk hρ hρ₁ (c := c)
  filter_upwards [hΦρ] with y hy
  filter_upwards [hy, hG.ae_eq_mk] with u hu heq
  simpa only [heq, F] using hu

end StandardBorel

end TauCeti
