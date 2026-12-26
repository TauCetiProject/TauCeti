/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Statistics.Bayes.LinearGaussian.MAP
public import TauCeti.Statistics.Bayes.Posterior
import TauCeti.MeasureTheory.Measure.Prod.SkewTranslation

/-!
# Bayes' theorem for additive noise

Let the data be `y = G u + η`, with the unknown `u` drawn from a prior `μ₀` on `X`, a measurable
observation map `G : X → E` into an additive commutative group, and noise `η` independent of `u`
with density `ρ` with respect to a right-invariant s-finite measure `ν` on `E` (Lebesgue measure,
in the classical case). Suppose the potential `Φ` matches the noise model:
`exp(-Φ(u; y)) = c(y) ρ(y - G u)` for every `u` and `y`. The factor `c(y)` is then positive and
finite as soon as `X` is nonempty, and the joint law of `(u, y)` is `μ₀.prod ν` weighted by
`ρ(y - G u)`. Writing `p(y) = ∫ ρ(y - G u) dμ₀(u)`:

* the evidence is `Z(y) = c(y) p(y)`, positive for every `y` when `μ₀ ≠ 0` and `G` and `ρ` are
  measurable; for a finite prior and integrable `ρ` it is finite for `ν`-almost every `y`, and
  for every `y` when `ρ` is bounded;
* the law of `y` is `ν` weighted by `p` (`MeasureTheory.Measure.map_add_prod_withDensity`, for an
  s-finite prior);
* the posterior is `μʸ = p(y)⁻¹ ρ(y - G ·) μ₀`, whatever the factor `c`; for an s-finite prior and
  measurable `G` and `ρ`, `y ↦ μʸ(A)` is measurable; and for a finite prior and an almost
  everywhere measurable `ρ` of finite integral the posterior kernel disintegrates the joint law:
  the joint law of `(u, y)` gives `A × B` the mass `∫_B μʸ(A) d(law of y)`.

The finiteness of `Z(y)` holds only almost everywhere in general, since `Z(y) / c(y)` is the
density of the law of `y`.

For Gaussian noise `N(0, Γ)` with positive definite `Γ` and the Gaussian potential
`Φ(u; y) = ½ ⟪y - G u, Γ⁻¹ (y - G u)⟫`, the factor is the normalizing constant
`(2π)^{q/2} (det Γ)^{1/2}` of the Gaussian density on `ℝ^q`; moreover, for a probability prior,
`0 < Z(y) ≤ 1` and the posterior is a probability measure for every `y`.

## Main results

* `TauCeti.evidence_eq_mul_lintegral_of_likelihood_eq`,
  `TauCeti.evidence_ne_top_iff_of_likelihood_eq`, `TauCeti.evidence_pos_of_likelihood_eq`,
  `TauCeti.ae_evidence_ne_top_of_likelihood_eq`, `TauCeti.evidence_ne_top_of_likelihood_eq`:
  the evidence `c(y) p(y)` and its positivity and finiteness.
* `TauCeti.bayesPosterior_eq_smul_withDensity_of_likelihood_eq`,
  `TauCeti.bayesPosterior_apply_of_likelihood_eq`,
  `TauCeti.bayesPosterior_apply_of_likelihood_eq'`: the posterior `p(y)⁻¹ ρ(y - G ·) μ₀`.
* `TauCeti.measurable_bayesPosterior_apply_of_likelihood_eq`,
  `TauCeti.setLIntegral_bayesPosterior_of_likelihood_eq`: the posterior kernel disintegrates the
  joint law of `(u, y)`.
* `TauCeti.bayes_additiveNoise`: **Bayes' theorem for additive noise**.
* `TauCeti.likelihood_gaussianPotential`: the Gaussian likelihood is a multiple of the Gaussian
  noise density at the residual.
* `TauCeti.bayes_gaussianNoise`: **Bayes' theorem for Gaussian noise**.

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

variable {X E : Type*} [MeasurableSpace X] [AddCommGroup E]
  {μ₀ : Measure X} {Φ : X → E → ℝ} {G : X → E} {ρ : E → ℝ≥0∞} {y : E} {c : ℝ≥0∞}

omit [MeasurableSpace X] in
/-- If the likelihood is `c * ρ (y - G u)` at some unknown `u`, then `c` is positive and finite,
since the likelihood is. -/
private theorem ne_zero_ne_top_of_likelihood_eq (hΦρ : ∀ u, likelihood Φ y u = c * ρ (y - G u))
    (u : X) : c ≠ 0 ∧ c ≠ ∞ := by
  have h := hΦρ u
  refine ⟨fun hc ↦ (likelihood_pos Φ y u).ne' (by rw [h, hc, zero_mul]), fun hc ↦ ?_⟩
  rcases eq_or_ne (ρ (y - G u)) 0 with h0 | h0
  · exact (likelihood_pos Φ y u).ne' (by rw [h, h0, mul_zero])
  · exact likelihood_ne_top Φ y u (by rw [h, hc, ENNReal.top_mul h0])

/-- If the likelihood is `c * ρ (y - G u)`, the evidence is `c * ∫ ρ (y - G u) dμ₀(u)`. -/
theorem evidence_eq_mul_lintegral_of_likelihood_eq
    (hΦρ : ∀ u, likelihood Φ y u = c * ρ (y - G u)) :
    evidence μ₀ Φ y = c * ∫⁻ u, ρ (y - G u) ∂μ₀ := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨u⟩⟩
  · simp [evidence_def, Measure.eq_zero_of_isEmpty μ₀]
  rw [evidence_def, ← lintegral_const_mul' _ _ (ne_zero_ne_top_of_likelihood_eq hΦρ u).2]
  exact lintegral_congr hΦρ

/-- If the likelihood is `c * ρ (y - G u)`, the evidence is finite exactly when
`∫ ρ (y - G u) dμ₀(u)` is. -/
theorem evidence_ne_top_iff_of_likelihood_eq (hΦρ : ∀ u, likelihood Φ y u = c * ρ (y - G u)) :
    evidence μ₀ Φ y ≠ ∞ ↔ ∫⁻ u, ρ (y - G u) ∂μ₀ ≠ ∞ := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨u⟩⟩
  · simp [evidence_def, Measure.eq_zero_of_isEmpty μ₀]
  obtain ⟨h0, htop⟩ := ne_zero_ne_top_of_likelihood_eq hΦρ u
  simp [evidence_eq_mul_lintegral_of_likelihood_eq hΦρ, ENNReal.mul_eq_top, h0, htop]

/-- If the likelihood is `c * ρ (y - G u)` with `u ↦ ρ (y - G u)` almost everywhere measurable,
the evidence of a nonzero prior is positive. -/
theorem evidence_pos_of_likelihood_eq [NeZero μ₀] (hm : AEMeasurable (fun u ↦ ρ (y - G u)) μ₀)
    (hΦρ : ∀ u, likelihood Φ y u = c * ρ (y - G u)) : 0 < evidence μ₀ Φ y := by
  have hlik : AEMeasurable (likelihood Φ y) μ₀ := by
    rw [show likelihood Φ y = fun u ↦ c * ρ (y - G u) from funext hΦρ]
    exact hm.const_mul c
  rw [pos_iff_ne_zero, evidence_def, Ne, lintegral_eq_zero_iff' hlik]
  intro h
  obtain ⟨u, hu⟩ := h.exists
  exact (likelihood_pos Φ y u).ne' hu

/-- If the likelihood is `c * ρ (y - G u)` with `ρ (y - G u)` bounded for `μ₀`-almost every `u`,
the evidence of a finite prior is finite. -/
theorem evidence_ne_top_of_likelihood_eq [IsFiniteMeasure μ₀]
    (hΦρ : ∀ u, likelihood Φ y u = c * ρ (y - G u)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hρM : ∀ᵐ u ∂μ₀, ρ (y - G u) ≤ M) : evidence μ₀ Φ y ≠ ∞ := by
  rw [evidence_ne_top_iff_of_likelihood_eq hΦρ]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hρM)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top hM (measure_ne_top μ₀ _)

/-- **The posterior for additive noise.** If the likelihood is `c * ρ (y - G u)`, the posterior is
the prior weighted by `ρ (y - G u)` and normalized by `∫ ρ (y - G u) dμ₀(u)`; it does not depend
on `c`. When this integral is `0` or `∞` both sides are the zero measure. -/
theorem bayesPosterior_eq_smul_withDensity_of_likelihood_eq
    (hΦρ : ∀ u, likelihood Φ y u = c * ρ (y - G u)) :
    bayesPosterior μ₀ Φ y = (∫⁻ u, ρ (y - G u) ∂μ₀)⁻¹ • μ₀.withDensity fun u ↦ ρ (y - G u) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨u⟩⟩
  · simp [bayesPosterior_def, Measure.eq_zero_of_isEmpty μ₀]
  obtain ⟨h0, htop⟩ := ne_zero_ne_top_of_likelihood_eq hΦρ u
  have hlik : likelihood Φ y = c • fun u ↦ ρ (y - G u) := by
    ext u
    rw [hΦρ, Pi.smul_apply, smul_eq_mul]
  rw [bayesPosterior_def, evidence_eq_mul_lintegral_of_likelihood_eq hΦρ, hlik,
    withDensity_smul' _ _ htop, smul_smul, ENNReal.mul_inv (.inl h0) (.inl htop),
    mul_right_comm, ENNReal.inv_mul_cancel h0 htop, one_mul]

/-- The posterior mass `p(y)⁻¹ ∫_A ρ (y - G u) dμ₀(u)` of a measurable set `A` when the
likelihood is `c * ρ (y - G u)`, with `p(y) = ∫ ρ (y - G u) dμ₀(u)`. -/
theorem bayesPosterior_apply_of_likelihood_eq (hΦρ : ∀ u, likelihood Φ y u = c * ρ (y - G u))
    {A : Set X} (hA : MeasurableSet A) :
    bayesPosterior μ₀ Φ y A =
      (∫⁻ u, ρ (y - G u) ∂μ₀)⁻¹ * ∫⁻ u in A, ρ (y - G u) ∂μ₀ := by
  rw [bayesPosterior_eq_smul_withDensity_of_likelihood_eq hΦρ, smul_apply,
    withDensity_apply _ hA, smul_eq_mul]

/-- The posterior mass `p(y)⁻¹ ∫_A ρ (y - G u) dμ₀(u)` of any set `A` under an s-finite prior when
the likelihood is `c * ρ (y - G u)`, with `p(y) = ∫ ρ (y - G u) dμ₀(u)`. -/
theorem bayesPosterior_apply_of_likelihood_eq' [SFinite μ₀]
    (hΦρ : ∀ u, likelihood Φ y u = c * ρ (y - G u)) (A : Set X) :
    bayesPosterior μ₀ Φ y A =
      (∫⁻ u, ρ (y - G u) ∂μ₀)⁻¹ * ∫⁻ u in A, ρ (y - G u) ∂μ₀ := by
  rw [bayesPosterior_eq_smul_withDensity_of_likelihood_eq hΦρ, smul_apply,
    withDensity_apply' _ A, smul_eq_mul]

variable [MeasurableSpace E] [MeasurableSub₂ E]

/-- If the likelihood is `c(y) ρ(y - G u)` for every `u` and `y`, with `G` and `ρ` measurable, the
posterior mass `y ↦ μʸ(A)` of a set is measurable for an s-finite prior. -/
theorem measurable_bayesPosterior_apply_of_likelihood_eq [SFinite μ₀] (hG : Measurable G)
    (hρ : Measurable ρ) {c : E → ℝ≥0∞} (hΦρ : ∀ u y, likelihood Φ y u = c y * ρ (y - G u))
    (A : Set X) : Measurable fun y ↦ bayesPosterior μ₀ Φ y A := by
  have hm : Measurable fun p : X × E ↦ ρ (p.2 - G p.1) :=
    hρ.comp (measurable_snd.sub (hG.comp measurable_fst))
  simp_rw [bayesPosterior_apply_of_likelihood_eq' (hΦρ · _) A]
  exact hm.lintegral_prod_left'.inv.mul (hm.lintegral_prod_left' (μ := μ₀.restrict A))

variable [MeasurableAdd₂ E] {ν : Measure E} [SFinite ν] [ν.IsAddRightInvariant]

/-- **The evidence is finite almost everywhere.** If the likelihood is `c(y) ρ(y - G u)` for every
`u` and `y`, with `G` measurable and `ρ` an almost everywhere measurable density of finite
integral for `ν`, the evidence of a finite prior is finite for `ν`-almost every `y`. -/
theorem ae_evidence_ne_top_of_likelihood_eq [IsFiniteMeasure μ₀] (hG : Measurable G)
    (hρ : AEMeasurable ρ ν) (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) {c : E → ℝ≥0∞}
    (hΦρ : ∀ u y, likelihood Φ y u = c y * ρ (y - G u)) : ∀ᵐ y ∂ν, evidence μ₀ Φ y ≠ ∞ :=
  (ae_lintegral_sub_ne_top hG hρ hρ₁).mono fun y hy ↦
    (evidence_ne_top_iff_of_likelihood_eq fun u ↦ hΦρ u y).2 hy

/-- **The posterior disintegrates the joint law.** If the likelihood is `c(y) ρ(y - G u)` for every
`u` and `y`, with `G` measurable and `ρ` an almost everywhere measurable density of finite integral
for `ν`, the joint law of `(u, G u + η)` under a finite prior gives `A × B` the mass
`∫_B μʸ(A) d(law of y)`. -/
theorem setLIntegral_bayesPosterior_of_likelihood_eq [IsFiniteMeasure μ₀] (hG : Measurable G)
    (hρ : AEMeasurable ρ ν) (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) {c : E → ℝ≥0∞}
    (hΦρ : ∀ u y, likelihood Φ y u = c y * ρ (y - G u)) (A : Set X) (B : Set E) :
    ∫⁻ y in B, bayesPosterior μ₀ Φ y A ∂((μ₀.prod (ν.withDensity ρ)).map fun p ↦ G p.1 + p.2) =
      (μ₀.prod (ν.withDensity ρ)).map (fun p ↦ (p.1, G p.1 + p.2)) (A ×ˢ B) := by
  have hh := hρ.comp_sub_comp_fst μ₀ hG
  have hfin := ae_lintegral_sub_ne_top hG hρ hρ₁ (μ := μ₀)
  simp_rw [add_comm (G _)]
  rw [map_add_prod_withDensity μ₀ hG hρ, map_skew_add_prod_withDensity μ₀ hG hρ,
    restrict_withDensity' B, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
      hh.lintegral_prod_left'.restrict (ae_restrict_of_ae (hfin.mono fun y hy ↦ hy.lt_top)),
    withDensity_apply' _ (A ×ˢ B), setLIntegral_prod_symm _ hh.restrict]
  refine lintegral_congr_ae (ae_restrict_of_ae (hfin.mono fun y hy ↦ ?_))
  dsimp only
  rw [Pi.mul_apply, bayesPosterior_apply_of_likelihood_eq' (fun u ↦ hΦρ u y) A]
  rcases eq_or_ne (∫⁻ u, ρ (y - G u) ∂μ₀) 0 with h0 | h0
  · -- the set integral is at most the whole integral, which is `0`
    have hA : ∫⁻ u in A, ρ (y - G u) ∂μ₀ = 0 :=
      le_antisymm ((setLIntegral_le_lintegral A _).trans_eq h0) zero_le
    rw [h0, zero_mul, hA]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hy, one_mul]

end AdditiveNoise

/-- **Bayes' theorem for additive noise.** Let `y = G u + η` with `u ∼ μ₀` and `η` independent of
`u` with density `ρ` of finite integral with respect to a right-invariant s-finite measure `ν` on
`E`, and let `exp(-Φ(u; y)) = c(y) ρ(y - G u)`. For a nonzero finite prior, the evidence is
positive for every `y` and finite for `ν`-almost every `y`, and for every `y` when `ρ` is bounded;
the law of `y` has density `∫ ρ(y - G u) dμ₀(u)` with respect to `ν`; and the posterior kernel
disintegrates the joint law of `(u, y)`. -/
theorem bayes_additiveNoise {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] {ν : Measure E} [SFinite ν] [ν.IsAddRightInvariant]
    (μ₀ : Measure X) [IsFiniteMeasure μ₀] [NeZero μ₀] (G : X → E) (hG : Measurable G)
    (ρ : E → ℝ≥0∞) (hρ : Measurable ρ) (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) (Φ : X → E → ℝ)
    (c : E → ℝ≥0∞) (hΦρ : ∀ u y, likelihood Φ y u = c y * ρ (y - G u)) :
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
  ⟨fun y ↦ evidence_pos_of_likelihood_eq
      (hρ.comp (measurable_const.sub hG)).aemeasurable (hΦρ · y),
    ae_evidence_ne_top_of_likelihood_eq hG hρ.aemeasurable hρ₁ hΦρ,
    fun ⟨_, hM⟩ y ↦ evidence_ne_top_of_likelihood_eq (hΦρ · y) ENNReal.coe_ne_top
      (ae_of_all _ fun _ ↦ hM _),
    by simp_rw [add_comm (G _)]; exact map_add_prod_withDensity μ₀ hG hρ.aemeasurable,
    fun A B ↦ ⟨measurable_bayesPosterior_apply_of_likelihood_eq hG hρ hΦρ A,
      (setLIntegral_bayesPosterior_of_likelihood_eq hG hρ.aemeasurable hρ₁ hΦρ A B).symm⟩⟩

section GaussianNoise

open Probability ProbabilityTheory

variable {X κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The Gaussian likelihood is a Gaussian density.** For a covariance `Γ` of positive
determinant, `exp(-½ ⟪y - G u, Γ⁻¹ (y - G u)⟫)` is the density of `N(0, Γ)` at the residual
`y - G u`, times the normalizing constant `(2π)^{q/2} (det Γ)^{1/2}`. -/
theorem likelihood_gaussianPotential {Γ : Matrix κ κ ℝ} (hΓ : 0 < Γ.det)
    (G : X → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (u : X) :
    likelihood (gaussianPotential Γ G) y u =
      (ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2)))⁻¹ *
        multivariateGaussianPDF 0 Γ (y - G u) := by
  have hK : 0 < (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) := by
    positivity
  simp only [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def, sub_zero]
  rw [ENNReal.ofReal_mul hK.le,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top,
    likelihood_def, gaussianPotential_def, neg_div]

/-- **Bayes' theorem for Gaussian noise.** For a probability prior, a measurable observation map
`G`, noise `N(0, Γ)` with `Γ` positive definite and the Gaussian potential, `0 < Z(y) ≤ 1` and
the posterior is a probability measure for every `y`, and the posterior kernel disintegrates the
joint law of `(u, G u + η)`. -/
theorem bayes_gaussianNoise [MeasurableSpace X] (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (G : X → EuclideanSpace ℝ κ) (hG : Measurable G) (Γ : Matrix κ κ ℝ) (hΓ : Γ.PosDef) :
    (∀ y, 0 < evidence μ₀ (gaussianPotential Γ G) y ∧ evidence μ₀ (gaussianPotential Γ G) y ≤ 1) ∧
      (∀ y, IsProbabilityMeasure (bayesPosterior μ₀ (gaussianPotential Γ G) y)) ∧
      ∀ (A : Set X) (B : Set (EuclideanSpace ℝ κ)),
        (μ₀.prod (multivariateGaussian 0 Γ)).map (fun p ↦ (p.1, G p.1 + p.2)) (A ×ˢ B) =
          ∫⁻ y in B, bayesPosterior μ₀ (gaussianPotential Γ G) y A
            ∂((μ₀.prod (multivariateGaussian 0 Γ)).map (fun p ↦ G p.1 + p.2)) := by
  have hm (y : EuclideanSpace ℝ κ) := measurable_gaussianPotential Γ hG y
  have hle (y : EuclideanSpace ℝ κ) : evidence μ₀ (gaussianPotential Γ G) y ≤ 1 :=
    (evidence_le_measure_univ fun u ↦ gaussianPotential_nonneg G u y hΓ.posSemidef).trans_eq
      measure_univ
  refine ⟨fun y ↦ ⟨evidence_pos (NeZero.ne μ₀) (hm y), hle y⟩, fun y ↦
    (isProbabilityMeasure_bayesPosterior_iff (NeZero.ne μ₀) (hm y)).2
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hle y)), fun A B ↦ ?_⟩
  rw [multivariateGaussian_eq_withDensity hΓ 0]
  exact (setLIntegral_bayesPosterior_of_likelihood_eq hG
    (measurable_multivariateGaussianPDF 0 Γ).aemeasurable
    (by rw [lintegral_multivariateGaussianPDF_eq_one hΓ]; exact ENNReal.one_ne_top)
    (fun u y ↦ likelihood_gaussianPotential hΓ.det_pos G y u) A B).symm

end GaussianNoise

end TauCeti
