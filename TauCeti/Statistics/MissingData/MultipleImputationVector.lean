/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin
public import TauCeti.Statistics.MissingData.MultipleImputation
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.Mixture
import TauCeti.Probability.Moments.SampleMean

/-!
# Rubin's combining rules for a vector estimand

`TauCeti.integral_rubinTotalVariance` proves the exact form of Rubin's combining rules for a
real estimand. This file lifts it to an estimand in a finite-dimensional real inner product
space: squares become outer products and variances become covariance forms
(`ProbabilityTheory.covarianceBilin`).

The lift goes through directions. Along a direction `w`, the scalar estimand `⟪w, θ⟫` has
posterior kernel `κ.map ⟪w, ·⟫`, whose posterior means and variances are almost surely
`⟪w, ∫ x ∂κ z⟫` and `covarianceBilin (κ z) w w`. So the scalar theorem gives the directional rules,
and polarization gives the full covariance forms.

## Main results

* `TauCeti.integral_rubinTotalVariance_inner`: the combining rules along one direction.
* `TauCeti.integral_rubinTotalVariance_bilin`: the combining rules for the covariance forms.
* `TauCeti.integral_rubinTotalVariance_vector`: the combining rules for an estimand in
  `EuclideanSpace ℝ ι`, entrywise in the covariance matrices: the multiple-imputation estimate is
  unbiased for the posterior mean, and both Rubin's total covariance matrix and the matrix
  `(θ - θ_MI)(θ - θ_MI)ᵀ` have mean `Cov(θ | Y_obs) + D⁻¹ B_∞`.

The roadmap suggests running the mixture step coordinatewise through
`ProbabilityTheory.Kernel.covariance_comp`; the directional reduction reuses the scalar theorem
instead, so the mixture step is `ProbabilityTheory.Kernel.variance_comp` applied to `⟪w, θ⟫`.
There is no counterpart in lean-CKSD.

## References

* R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 3rd ed., Wiley
  (2019), Section 10.2, pp. 233–234.
* D. B. Rubin, *Multiple Imputation for Nonresponse in Surveys*, Wiley (1987).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti

variable {M : Type*} [MeasurableSpace M]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

section Inner

variable (ν : Measure M) [IsProbabilityMeasure ν] (κ : Kernel M E) [IsMarkovKernel κ]

omit [IsMarkovKernel κ] in
/-- Along a direction `w`, the scalar estimand `⟪w, θ⟫` has, at every imputation `z` whose
completed-data posterior is square-integrable, posterior mean `⟪w, ∫ x ∂κ z⟫` and posterior
variance `covarianceBilin (κ z) w w`. -/
theorem integral_map_inner_and_variance_map_inner {z : M} [IsFiniteMeasure (κ z)]
    (hz : MemLp id 2 (κ z)) (w : E) :
    ∫ x, x ∂κ.map (fun x ↦ ⟪w, x⟫) z = ⟪w, ∫ x, x ∂κ z⟫ ∧
      variance id (κ.map (fun x ↦ ⟪w, x⟫) z) = covarianceBilin (κ z) w w := by
  have hf : Measurable fun x : E ↦ ⟪w, x⟫ := (continuous_const.inner continuous_id).measurable
  rw [Kernel.map_apply κ hf]
  refine ⟨?_, ?_⟩
  · rw [integral_map (f := fun x : ℝ ↦ x) hf.aemeasurable aestronglyMeasurable_id]
    exact integral_inner (hz.integrable one_le_two) w
  · rw [variance_map aemeasurable_id hf.aemeasurable, covarianceBilin_self hz]
    rfl

variable [SecondCountableTopology E]

omit [IsProbabilityMeasure ν] [IsMarkovKernel κ] in
/-- The scalar kernel `κ.map ⟪w, ·⟫` inherits the square-integrability of `κ ∘ₘ ν`, and its
mixture variance and the variance of its posterior means are the covariance forms along `w`. -/
theorem integrable_sq_and_variance_comp_map_inner [IsFiniteMeasure ν] [IsFiniteKernel κ]
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) (κ ∘ₘ ν)) (w : E) :
    Integrable (fun x : ℝ ↦ x ^ 2) (κ.map (fun x ↦ ⟪w, x⟫) ∘ₘ ν) ∧
      variance id (κ.map (fun x ↦ ⟪w, x⟫) ∘ₘ ν) = covarianceBilin (κ ∘ₘ ν) w w ∧
      variance (fun z ↦ ∫ x, x ∂κ.map (fun x ↦ ⟪w, x⟫) z) ν =
        covarianceBilin (ν.map fun z ↦ ∫ x, x ∂κ z) w w := by
  set f : E → ℝ := fun x ↦ ⟪w, x⟫
  have hf : Measurable f := (continuous_const.inner continuous_id).measurable
  have hX : MemLp id 2 (κ ∘ₘ ν) := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 h2
  have hmap : (κ.map f) ∘ₘ ν = (κ ∘ₘ ν).map f := (Measure.map_comp ν κ hf).symm
  have hgood := ((Measure.memLp_two_bind_iff κ.aemeasurable aestronglyMeasurable_id).1 hX).1
  have hm : MemLp (fun z ↦ ∫ x, x ∂κ z) 2 ν :=
    Measure.memLp_integral_bind one_le_two (c := κ.bound.toNNReal) κ.aemeasurable
      (ae_of_all _ fun z ↦ (κ.measure_le_bound z _).trans_eq
        (ENNReal.coe_toNNReal κ.bound_ne_top).symm) hX
  refine ⟨?_, ?_, ?_⟩
  · rw [hmap, integrable_map_measure (by fun_prop) hf.aemeasurable]
    exact ((innerSL ℝ w).comp_memLp' hX).integrable_sq
  · rw [hmap, variance_map aemeasurable_id hf.aemeasurable, covarianceBilin_self hX]
    rfl
  · rw [covarianceBilin_self ((memLp_map_measure_iff aestronglyMeasurable_id
      hm.aestronglyMeasurable.aemeasurable).2 hm),
      variance_map hf.aemeasurable hm.aestronglyMeasurable.aemeasurable]
    exact variance_congr
      (hgood.mono fun z hz ↦ (integral_map_inner_and_variance_map_inner κ hz w).1)

/-- **Rubin's combining rules along a direction.** Let the `D ≥ 2` imputations be drawn
independently from `ν`, and let `θ` be drawn from `κ ∘ₘ ν`, with `‖θ‖²` integrable, independently
of them. For every direction `w`, the total variance of the scalar estimand `⟪w, θ⟫` and the
mean-square error `⟪w, θ - θ_MI⟫²` have mean `covarianceBilin (κ ∘ₘ ν) w w + D⁻¹ B_∞(w, w)`, where
`B_∞` is the covariance of the law of the completed-data posterior means. -/
theorem integral_rubinTotalVariance_inner (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) (κ ∘ₘ ν)) {D : ℕ}
    (hD : 2 ≤ D) (w : E) :
    ∫ z, ((D : ℝ)⁻¹ * ∑ d, covarianceBilin (κ (z d)) w w + (1 + (D : ℝ)⁻¹) *
        (((D : ℝ) - 1)⁻¹ * ∑ d, ⟪w, ∫ x, x ∂κ (z d) - (D : ℝ)⁻¹ • ∑ d', ∫ x, x ∂κ (z d')⟫ ^ 2))
        ∂(Measure.pi fun _ : Fin D ↦ ν) =
      covarianceBilin (κ ∘ₘ ν) w w + (D : ℝ)⁻¹ * covarianceBilin (ν.map fun z ↦ ∫ x, x ∂κ z) w w ∧
    ∫ p, ⟪w, p.1 - (D : ℝ)⁻¹ • ∑ d, ∫ x, x ∂κ (p.2 d)⟫ ^ 2
        ∂((κ ∘ₘ ν).prod (Measure.pi fun _ : Fin D ↦ ν)) =
      covarianceBilin (κ ∘ₘ ν) w w +
        (D : ℝ)⁻¹ * covarianceBilin (ν.map fun z ↦ ∫ x, x ∂κ z) w w := by
  set f : E → ℝ := fun x ↦ ⟪w, x⟫
  have hf : Measurable f := (continuous_const.inner continuous_id).measurable
  set P := Measure.pi fun _ : Fin D ↦ ν
  have hX : MemLp id 2 (κ ∘ₘ ν) := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 h2
  have : IsMarkovKernel (κ.map f) := Kernel.IsMarkovKernel.map κ hf
  have hmap : (κ.map f) ∘ₘ ν = (κ ∘ₘ ν).map f := (Measure.map_comp ν κ hf).symm
  obtain ⟨h2w, hC1, hC2⟩ := integrable_sq_and_variance_comp_map_inner ν κ h2 w
  obtain ⟨-, hT, hS⟩ := integral_rubinTotalVariance ν (κ.map f) h2w hD
  rw [hC1, hC2] at hT hS
  have hgood := ((Measure.memLp_two_bind_iff κ.aemeasurable aestronglyMeasurable_id).1 hX).1
  have hP : ∀ᵐ z ∂P, ∀ d, MemLp id 2 (κ (z d)) := ae_all_iff.2 fun d ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin D ↦ ν) (i := d)).eventually hgood
  have hbar (z : Fin D → M) (hz : ∀ d, MemLp id 2 (κ (z d))) :
      miMean (κ.map f) z = ⟪w, (D : ℝ)⁻¹ • ∑ d, ∫ x, x ∂κ (z d)⟫ := by
    have hmw (d : Fin D) : ∫ x, x ∂(κ.map f) (z d) = ⟪w, ∫ x, x ∂κ (z d)⟫ :=
      (integral_map_inner_and_variance_map_inner κ (hz d) w).1
    simp only [miMean_def, inner_smul_right, inner_sum, hmw]
  refine ⟨?_, ?_⟩
  · rw [← hT]
    refine integral_congr_ae (hP.mono fun z hz ↦ ?_)
    have hmw (d : Fin D) : ∫ x, x ∂(κ.map f) (z d) = ⟪w, ∫ x, x ∂κ (z d)⟫ :=
      (integral_map_inner_and_variance_map_inner κ (hz d) w).1
    have hvw (d : Fin D) : variance id ((κ.map f) (z d)) = covarianceBilin (κ (z d)) w w :=
      (integral_map_inner_and_variance_map_inner κ (hz d) w).2
    simp only [rubinTotalVariance_def, miWithin_def, miBetween_def, hbar z hz, hmw, hvw,
      inner_sub_right]
  · have hid : MemLp (fun x : ℝ ↦ x) 2 ((κ.map f) ∘ₘ ν) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2w
    have hmf : MemLp (fun z ↦ ∫ x, x ∂(κ.map f) z) 2 ν := Measure.memLp_integral_bind one_le_two
      (c := 1) (κ.map f).aemeasurable (ae_of_all _ fun _ ↦ by simp) hid
    have hg : AEStronglyMeasurable (fun q : ℝ × (Fin D → M) ↦ (q.1 - miMean (κ.map f) q.2) ^ 2)
        (((κ ∘ₘ ν).map f).prod P) := by
      rw [← hmap]
      exact ((hid.comp_fst P).sub
        ((memLp_miMean ν (κ.map f) hmf).comp_snd _)).aestronglyMeasurable.pow 2
    have hprod : ((κ ∘ₘ ν).map f).prod P = ((κ ∘ₘ ν).prod P).map (Prod.map f id) := by
      rw [← Measure.map_prod_map_of_aemeasurable _ _ hf.aemeasurable aemeasurable_id,
        Measure.map_id]
    rw [← hS, hmap, hprod, integral_map (hf.aemeasurable.prodMap aemeasurable_id) (hprod ▸ hg)]
    refine integral_congr_ae ((Measure.quasiMeasurePreserving_snd).ae hP |>.mono fun q hq ↦ ?_)
    simp only [Prod.map_fst, Prod.map_snd, id, hbar q.2 hq, f, inner_sub_right]

omit [IsProbabilityMeasure ν] [IsMarkovKernel κ] in
/-- The integrands of `TauCeti.integral_rubinTotalVariance_inner` are integrable. -/
theorem integrable_rubinTotalVariance_inner [IsFiniteMeasure ν] [IsFiniteKernel κ]
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) (κ ∘ₘ ν)) {D : ℕ}
    (w : E) :
    Integrable (fun z ↦ (D : ℝ)⁻¹ * ∑ d, covarianceBilin (κ (z d)) w w + (1 + (D : ℝ)⁻¹) *
        (((D : ℝ) - 1)⁻¹ * ∑ d, ⟪w, ∫ x, x ∂κ (z d) - (D : ℝ)⁻¹ • ∑ d', ∫ x, x ∂κ (z d')⟫ ^ 2))
        (Measure.pi fun _ : Fin D ↦ ν) ∧
    Integrable (fun p ↦ ⟪w, p.1 - (D : ℝ)⁻¹ • ∑ d, ∫ x, x ∂κ (p.2 d)⟫ ^ 2)
        ((κ ∘ₘ ν).prod (Measure.pi fun _ : Fin D ↦ ν)) := by
  set P := Measure.pi fun _ : Fin D ↦ ν
  have hX : MemLp id 2 (κ ∘ₘ ν) := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 h2
  have hm : MemLp (fun z ↦ ∫ x, x ∂κ z) 2 ν :=
    Measure.memLp_integral_bind one_le_two (c := κ.bound.toNNReal) κ.aemeasurable
      (ae_of_all _ fun z ↦ (κ.measure_le_bound z _).trans_eq
        (ENNReal.coe_toNNReal κ.bound_ne_top).symm) hX
  -- the law of a coordinate under `P` is a finite multiple of `ν`
  have hmd (d : Fin D) : MemLp (fun z : Fin D → M ↦ ∫ x, x ∂κ (z d)) 2 P := by
    have hev : P.map (fun z ↦ z d) = (∏ _j ∈ Finset.univ.erase d, ν Set.univ) • ν :=
      Measure.pi_map_eval _ d
    refine MemLp.comp_of_map (g := fun z ↦ ∫ x, x ∂κ z) ?_ (measurable_pi_apply d).aemeasurable
    rw [hev]
    exact hm.smul_measure (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top ν Set.univ)
  have hbar : MemLp (fun z : Fin D → M ↦ (D : ℝ)⁻¹ • ∑ d', ∫ x, x ∂κ (z d')) 2 P :=
    (memLp_finsetSum _ fun d _ ↦ hmd d).const_smul _
  -- The component covariances along `w` are almost everywhere the component variances of
  -- `⟪w, ·⟫`, which are integrable.
  have hgood := ((Measure.memLp_two_bind_iff κ.aemeasurable aestronglyMeasurable_id).1 hX).1
  have hcov : Integrable (fun z ↦ covarianceBilin (κ z) w w) ν :=
    (κ.integrable_variance ((innerSL ℝ w).comp_memLp' hX)).congr
      (hgood.mono fun z hz ↦ (covarianceBilin_self hz w).symm)
  refine ⟨?_, ?_⟩
  · refine ((integrable_finsetSum _ fun d _ ↦
      integrable_comp_eval (X := fun _ : Fin D ↦ M) (μ := fun _ ↦ ν) hcov).const_mul _).add
      (((integrable_finsetSum _ fun d _ ↦ ?_).const_mul _).const_mul _)
    exact ((innerSL ℝ w).comp_memLp' ((hmd d).sub hbar)).integrable_sq
  · exact ((innerSL ℝ w).comp_memLp' ((hX.comp_fst P).sub (hbar.comp_snd _))).integrable_sq

/-- **Rubin's combining rules for the covariance form.** Under the hypotheses of
`TauCeti.integral_rubinTotalVariance_inner`, for all directions `u` and `v` the bilinear forms of
Rubin's total covariance and of `(θ - θ_MI)(θ - θ_MI)ᵀ` have mean
`covarianceBilin (κ ∘ₘ ν) u v + D⁻¹ B_∞(u, v)`. The proof polarizes the directional rules. -/
theorem integral_rubinTotalVariance_bilin (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) (κ ∘ₘ ν)) {D : ℕ}
    (hD : 2 ≤ D) (u v : E) :
    ∫ z, ((D : ℝ)⁻¹ * ∑ d, covarianceBilin (κ (z d)) u v + (1 + (D : ℝ)⁻¹) *
        (((D : ℝ) - 1)⁻¹ * ∑ d, ⟪u, ∫ x, x ∂κ (z d) - (D : ℝ)⁻¹ • ∑ d', ∫ x, x ∂κ (z d')⟫ *
          ⟪v, ∫ x, x ∂κ (z d) - (D : ℝ)⁻¹ • ∑ d', ∫ x, x ∂κ (z d')⟫))
        ∂(Measure.pi fun _ : Fin D ↦ ν) =
      covarianceBilin (κ ∘ₘ ν) u v + (D : ℝ)⁻¹ * covarianceBilin (ν.map fun z ↦ ∫ x, x ∂κ z) u v ∧
    ∫ p, ⟪u, p.1 - (D : ℝ)⁻¹ • ∑ d, ∫ x, x ∂κ (p.2 d)⟫ *
        ⟪v, p.1 - (D : ℝ)⁻¹ • ∑ d, ∫ x, x ∂κ (p.2 d)⟫
        ∂((κ ∘ₘ ν).prod (Measure.pi fun _ : Fin D ↦ ν)) =
      covarianceBilin (κ ∘ₘ ν) u v +
        (D : ℝ)⁻¹ * covarianceBilin (ν.map fun z ↦ ∫ x, x ∂κ z) u v := by
  obtain ⟨h₁, h₁'⟩ := integral_rubinTotalVariance_inner ν κ h2 hD (u + v)
  obtain ⟨h₂, h₂'⟩ := integral_rubinTotalVariance_inner ν κ h2 hD (u - v)
  obtain ⟨i₁, i₁'⟩ := integrable_rubinTotalVariance_inner ν κ h2 (D := D) (u + v)
  obtain ⟨i₂, i₂'⟩ := integrable_rubinTotalVariance_inner ν κ h2 (D := D) (u - v)
  -- Polarization: `4 Φ(u, v) = Φ(u + v, u + v) - Φ(u - v, u - v)` for both kinds of forms.
  have hpol (μ : Measure E) : covarianceBilin μ u v =
      (covarianceBilin μ (u + v) (u + v) - covarianceBilin μ (u - v) (u - v)) / 4 := by
    simp only [map_add, map_sub, add_apply, sub_apply, covarianceBilin_comm (μ := μ) v u]
    ring
  have hsq (x : E) : ⟪u, x⟫ * ⟪v, x⟫ = (⟪u + v, x⟫ ^ 2 - ⟪u - v, x⟫ ^ 2) / 4 := by
    simp only [inner_add_left, inner_sub_left]
    ring
  have e := integral_sub i₁ i₂
  have e' := integral_sub i₁' i₂'
  rw [h₁, h₂] at e
  rw [h₁', h₂'] at e'
  constructor
  · convert congrArg (· / 4) e using 1
    · rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [hpol, hsq, ← Finset.sum_div, Finset.sum_sub_distrib]
      ring
    · simp only [hpol]
      ring
  · convert congrArg (· / 4) e' using 1
    · rw [← integral_div]
      simp only [hsq]
    · simp only [hpol]
      ring

end Inner

section Vector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Rubin's combining rules for a vector estimand, exact form.** Given the observed data, let
the `D ≥ 2` imputations be drawn independently from the posterior predictive law `ν`, and let `θ`
be drawn from the observed-data posterior `κ ∘ₘ ν` of a Markov kernel `κ`, with `‖θ‖²`
integrable, independently of them. Then the multiple-imputation estimate `θ_MI` has mean
`E(θ | Y_obs)`, and both Rubin's total covariance matrix
`T = D⁻¹ ∑_d Cov(κ z_d) + (1 + D⁻¹) (D - 1)⁻¹ ∑_d (m_d - θ_MI)(m_d - θ_MI)ᵀ` and the matrix
`(θ - θ_MI)(θ - θ_MI)ᵀ` have mean `Cov(θ | Y_obs) + D⁻¹ B_∞`, where `m_d` is the mean of `κ z_d` and
`B_∞` is the covariance matrix of the law of the completed-data posterior means. -/
theorem integral_rubinTotalVariance_vector (ν : Measure M) [IsProbabilityMeasure ν]
    (κ : Kernel M (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) (κ ∘ₘ ν)) {D : ℕ} (hD : 2 ≤ D) :
    let mean : M → EuclideanSpace ℝ ι := fun z ↦ ∫ x, x ∂κ z
    let bar : (Fin D → M) → EuclideanSpace ℝ ι := fun z ↦ (D : ℝ)⁻¹ • ∑ d, mean (z d)
    let cov : Measure (EuclideanSpace ℝ ι) → Matrix ι ι ℝ := fun μ ↦
      Matrix.of fun i j ↦ covarianceBilin μ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let T : (Fin D → M) → Matrix ι ι ℝ := fun z ↦
      (D : ℝ)⁻¹ • ∑ d, cov (κ (z d)) + (1 + (D : ℝ)⁻¹) • (((D : ℝ) - 1)⁻¹ •
        ∑ d, Matrix.of fun i j ↦ (mean (z d) - bar z) i * (mean (z d) - bar z) j)
    ∫ z, bar z ∂(Measure.pi fun _ : Fin D ↦ ν) = ∫ x, x ∂(κ ∘ₘ ν) ∧
      (∀ i j, ∫ z, T z i j ∂(Measure.pi fun _ : Fin D ↦ ν) =
        cov (κ ∘ₘ ν) i j + (D : ℝ)⁻¹ * cov (ν.map mean) i j) ∧
      ∀ i j, ∫ p, (p.1 - bar p.2) i * (p.1 - bar p.2) j
          ∂((κ ∘ₘ ν).prod (Measure.pi fun _ : Fin D ↦ ν)) =
        cov (κ ∘ₘ ν) i j + (D : ℝ)⁻¹ * cov (ν.map mean) i j := by
  intro mean bar cov T
  have hX : MemLp id 2 (κ ∘ₘ ν) := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 h2
  have hm : MemLp mean 2 ν :=
    Measure.memLp_integral_bind one_le_two (c := 1) κ.aemeasurable (ae_of_all _ fun _ ↦ by simp) hX
  have : NeZero D := ⟨by omega⟩
  have hc (x : EuclideanSpace ℝ ι) (i : ι) : x i = ⟪EuclideanSpace.single i 1, x⟫ := by
    simp [EuclideanSpace.inner_single_left]
  refine ⟨?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hbar (z : Fin D → M) : bar z = finiteMean ℝ fun d ↦ mean (z d) := by
      rw [finiteMean_eq_inv_smul_sum, Fintype.card_fin]
    simp only [hbar]
    rw [integral_finiteMean_pi (hm.integrable one_le_two)]
    exact (Measure.integral_bind (f := fun x ↦ x) κ.aemeasurable (hX.integrable one_le_two)).symm
  · refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans
      (integral_rubinTotalVariance_bilin ν κ h2 hD _ _).1
    simp only [T, cov, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      smul_eq_mul, hc _ i, hc _ j, mean, bar]
  · refine (integral_congr_ae (ae_of_all _ fun p ↦ ?_)).trans
      (integral_rubinTotalVariance_bilin ν κ h2 hD _ _).2
    simp only [hc _ i, hc _ j, mean, bar]

end Vector

end TauCeti
