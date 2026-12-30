/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.InfluenceFunction
public import TauCeti.Probability.Quantile
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Statistics.Asymptotic.QuantileFunctional
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Moments.Variance

/-!
# The quantile functional along bounded tilts

Let `P` be a probability measure on `ℝ` with distribution function `F`, `0 < p < 1`, and
`q = P.quantile p`. Along the bounded tilt `dP_t = (1 + t g) dP` in a bounded mean-zero direction
`g`, the distribution function is `F_t(x) = F(x) + t ∫_{x' ≤ x} g dP` for small `t`. Suppose that
`F` has a positive derivative `d` at `q`; atoms of `P` away from `q` are allowed. The perturbation
`G(y) = ∫_{x ≤ y} g dP` is bounded and continuous at `q`. Applying
`TauCeti.hasHadamardDerivWithinAt_quantileFunctional` along the line `F + t G` gives the
derivative `-G(q) / d = ∫ (p - 1{x ≤ q}) / d · g dP` at zero. Hence the
`p`-quantile is pathwise differentiable in the nonparametric model, relative to the bounded tilts,
with canonical gradient `(p - 1{x ≤ q}) / d`, whose squared norm is `p (1 - p) / d²`.

A law with a density that is continuous and positive at `q` satisfies these hypotheses, with `d`
the value of the density at `q`.

## Main results

* `MeasureTheory.Measure.cdf_tiltPath_of_lt`: the distribution function of a bounded tilt.
* `MeasureTheory.Measure.hasDerivAt_quantile_tiltPath_of_hasDerivAt_cdf`,
  `MeasureTheory.Measure.hasDerivAt_quantile_tiltPath`: the derivative of the quantile along a
  bounded tilt, for a law whose distribution function has a positive derivative at the quantile,
  and for a law with a density continuous and positive there.
* `MeasureTheory.Measure.efficientInfluence_quantile_tiltPath_of_hasDerivAt_cdf`,
  `MeasureTheory.Measure.efficientInfluence_quantile_tiltPath`: the canonical gradient
  `(p - 1{x ≤ q}) / d` of the quantile relative to the bounded tilts, with squared norm
  `p (1 - p) / d²`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 21.3
  (p. 306), for the quantile derivative underlying the influence function, and §25.3 and
  Example 25.24 (p. 368), for the nonparametric model and its bounded tilts.
-/

public section

noncomputable section

open Filter Set Topology TauCeti ProbabilityTheory
open scoped InnerProductSpace

namespace MeasureTheory.Measure

variable {P : Measure ℝ} {g : ℝ → ℝ} {C t p : ℝ}

/-- **The distribution function of a bounded tilt.** For a probability measure `P` on `ℝ`, a
direction `g` with `|g| ≤ C` almost everywhere and `∫ g dP = 0`, and `|t| C < 1`, the tilt
`dP_t = (1 + t g) dP` has distribution function `F_t(x) = F(x) + t ∫_{y ≤ x} g dP`. -/
theorem cdf_tiltPath_of_lt [IsProbabilityMeasure P] (hg : AEStronglyMeasurable g P)
    (hC : ∀ᵐ x ∂P, |g x| ≤ C) (hmean : ∫ x, g x ∂P = 0) (ht : |t| * C < 1) (x : ℝ) :
    cdf (tiltPath P g C t) x = cdf P x + t * ∫ y in Iic x, g y ∂P := by
  have := isProbabilityMeasure_tiltPath hg hC hmean t
  rw [← integral_indicator_Iic_one_eq_cdf, ← integral_indicator_Iic_one_eq_cdf,
    Pi.one_def, integral_tiltPath_of_lt ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      hg hC ht]
  congr 2
  simpa only [smul_eq_mul] using
    (integral_indicator_one_smul (𝕜 := ℝ) (μ := P) (f := g) (measurableSet_Iic (a := x)))

/-- Near `t = 0` the bounded tilts satisfy `|t| C < 1`, so their distribution functions are
given by `cdf_tiltPath_of_lt`. -/
theorem eventually_cdf_tiltPath [IsProbabilityMeasure P] (hg : AEStronglyMeasurable g P)
    (hC : ∀ᵐ x ∂P, |g x| ≤ C) (hmean : ∫ x, g x ∂P = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |t| * C < 1 ∧
      ∀ x, cdf (tiltPath P g C t) x = cdf P x + t * ∫ y in Iic x, g y ∂P := by
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * C < 1 :=
    ((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds zero_lt_one)
  filter_upwards [hsmall] with t ht using ⟨ht, cdf_tiltPath_of_lt hg hC hmean ht⟩

/-- **The derivative of the quantile along a bounded tilt.** Let `P` be a probability measure on
`ℝ`, `0 < p < 1`, and suppose that the distribution function of `P` has a positive derivative `d`
at `q = P.quantile p`. For a direction `g` with `|g| ≤ C` almost everywhere and `∫ g dP = 0`, the
quantile of the bounded tilt `dP_t = (1 + t g) dP` has derivative `∫ (p - 1{x ≤ q}) / d · g dP` at
`t = 0`. -/
theorem hasDerivAt_quantile_tiltPath_of_hasDerivAt_cdf [IsProbabilityMeasure P]
    (hp : p ∈ Ioo 0 1) {d : ℝ} (hF : HasDerivAt (cdf P) d (P.quantile p)) (hd : 0 < d)
    (hg : AEStronglyMeasurable g P) (hC : ∀ᵐ x ∂P, |g x| ≤ C) (hmean : ∫ x, g x ∂P = 0) :
    HasDerivAt (fun t ↦ (tiltPath P g C t).quantile p)
      (∫ x, (p - (Iic (P.quantile p)).indicator 1 x) / d * g x ∂P) 0 := by
  set q := P.quantile p
  set G := fun y ↦ ∫ x in Iic y, g x ∂P
  have hq0 : P {q} = 0 := (continuousAt_cdf_iff P q).1 hF.continuousAt
  have hFq : cdf P q = p := cdf_quantile' P hp.1 hp.2 hq0
  have hgi : Integrable g P := Integrable.of_bound hg C (by simpa using hC)
  have hGc : ContinuousAt G q := by
    refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
    · have hleft := (hgi.integrableOn (s := Iio q)).tendsto_integral_Iic_nhdsLT
      rw [setIntegral_congr_set (Iio_ae_eq_Iic' hq0)] at hleft
      exact hleft
    · exact hgi.integrableOn.tendsto_integral_Iic_nhdsGT (lt_add_one q)
  let θ : BoundedFn ℝ := ⟨cdf P, memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg P x)] using cdf_le_one P x⟩⟩
  let v : BoundedFn ℝ := ⟨G, memℓp_infty ⟨∫ x, ‖g x‖ ∂P, by
    rintro _ ⟨y, rfl⟩
    exact (norm_integral_le_integral_norm g).trans
      (setIntegral_le_integral hgi.norm (ae_of_all _ fun _ ↦ norm_nonneg _))⟩⟩
  have hθ : ⇑θ = cdf P := by simp only [θ, lp.coe_mk]
  have hv : ⇑v = G := by simp only [v, lp.coe_mk]
  have heq : ∀ᶠ t : ℝ in 𝓝 0, ⇑(θ + t • v) = cdf (tiltPath P g C t) := by
    filter_upwards [eventually_cdf_tiltPath hg hC hmean] with t ht
    funext y
    simpa only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hθ, hv, G] using (ht.2 y).symm
  have hD := hasHadamardDerivWithinAt_quantileFunctional P hθ hFq hF hd
  have hneg : ContinuousAt ⇑(-v) q := by
    simpa only [FunLike.coe_neg, hv] using hGc.neg
  have hline := hD.hasDerivAt (v := v) (by rwa [mem_ofPred_eq, hv]) hneg (by
    filter_upwards [heq] with t ht
    rw [ht]
    exact monotone_cdf _)
  rw [hgi.integral_sub_indicator_div_mul_eq hmean measurableSet_Iic]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun t ↦ quantileFunctional p (θ + t • v)) ?_
  · simpa only [smul_apply, lp.evalCLM_apply, smul_eq_mul, neg_mul,
      div_eq_inv_mul, mul_neg, hv, G] using hline
  · filter_upwards [heq] with t ht
    rw [quantile_def, quantileFunctional_def, ht]

/-- **The derivative of the quantile along a bounded tilt, for a law with a density.** Let `P` be
a probability measure on `ℝ` with a density `dens` that is continuous and positive at
`q = P.quantile p`, `0 < p < 1`. For a direction `g` with `|g| ≤ C` almost everywhere and
`∫ g dP = 0`, the quantile of the bounded tilt `dP_t = (1 + t g) dP` has derivative
`∫ (p - 1{x ≤ q}) / dens q · g dP` at `t = 0`. -/
theorem hasDerivAt_quantile_tiltPath (P : Measure ℝ) [IsProbabilityMeasure P] (dens : ℝ → ℝ)
    (hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (dens x))) (hdens : AEMeasurable dens)
    (p : ℝ) (hp : p ∈ Ioo 0 1) (hcont : ContinuousAt dens (P.quantile p))
    (hpos : 0 < dens (P.quantile p)) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g P) (C : ℝ)
    (hC : ∀ᵐ x ∂P, |g x| ≤ C) (hmean : ∫ x, g x ∂P = 0) :
    HasDerivAt (fun t ↦ (tiltPath P g C t).quantile p)
      (∫ x, (p - (Iic (P.quantile p)).indicator 1 x) / dens (P.quantile p) * g x ∂P) 0 :=
  hasDerivAt_quantile_tiltPath_of_hasDerivAt_cdf hp
    (Probability.hasDerivAt_cdf_of_eq_withDensity_of_nonneg hP hdens hcont hpos.le)
    hpos hg hC hmean

/-- **The canonical gradient of the quantile.** Let `P` be a probability measure on `ℝ`,
`0 < p < 1`, and suppose that the distribution function of `P` has a positive derivative `d`
at `q = P.quantile p`. Then the bounded tilts `dP_t = (1 + t g) dP`, indexed by the bounded
measurable directions `g` of mean zero together with a bound `C` of `|g|`, form a path family in
the nonparametric model along which the quantile is pathwise differentiable. The canonical
gradient of every pathwise derivative is `(p - 1{x ≤ q}) / d`, with squared norm
`p (1 - p) / d²`. -/
theorem efficientInfluence_quantile_tiltPath_of_hasDerivAt_cdf (P : Measure ℝ)
    [IsProbabilityMeasure P] (p : ℝ) (hp : p ∈ Ioo 0 1) {d : ℝ}
    (hF : HasDerivAt (cdf P) d (P.quantile p)) (hd : 0 < d) :
    ∃ F : PathFamily univ P P
        {c : (ℝ → ℝ) × ℝ // Measurable c.1 ∧ (∀ x, |c.1 x| ≤ c.2) ∧ ∫ x, c.1 x ∂P = 0},
      (∀ i t, F.path i t = tiltPath P i.val.1 i.val.2 t) ∧
      (∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
        (fun i t ↦ WithLp.toLp 2 fun _ ↦ (F.path i t).quantile p) ψ') ∧
      ∀ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
          (fun i t ↦ WithLp.toLp 2 fun _ ↦ (F.path i t).quantile p) ψ' →
        (efficientInfluence F ψ' 0 : ℝ → ℝ) =ᵐ[P]
            (fun x ↦ (p - (Iic (P.quantile p)).indicator 1 x) / d) ∧
          ‖efficientInfluence F ψ' 0‖ ^ 2 = p * (1 - p) / d ^ 2 := by
  set q := P.quantile p
  set h : ℝ → ℝ := fun x ↦ (p - (Iic q).indicator 1 x) / d
  have hind : Integrable ((Iic q).indicator (1 : ℝ → ℝ)) P :=
    (integrable_const 1).indicator measurableSet_Iic
  have hmem : MemLp h 2 P :=
    (((memLp_const p).sub ((memLp_const (1 : ℝ)).indicator
      (measurableSet_Iic (a := q)).nullMeasurableSet)).const_mul d⁻¹).ae_eq
      (ae_of_all _ fun x ↦ by simp only [h, div_eq_inv_mul, Pi.one_def, Pi.sub_apply])
  have hI : ∫ x, (Iic q).indicator 1 x ∂P = p := by
    rw [integral_indicator_Iic_one_eq_cdf]
    exact cdf_quantile' P hp.1 hp.2 ((continuousAt_cdf_iff P q).1 hF.continuousAt)
  have hφ : hmem.toLp h ∈ P.meanZeroL2 ℝ := by
    refine mem_meanZeroL2_iff.2 ((integral_congr_ae hmem.coeFn_toLp).trans ?_)
    rw [integral_div, integral_sub (integrable_const p) hind, hI]
    simp
  obtain ⟨F, hpath, hder, heff⟩ := efficientInfluence_eq_of_hasDerivWithinAt_tiltPath P
    (fun Q ↦ Q.quantile p) hφ fun g C hg hC hmean ↦ by
      have hD : ∫ x, hmem.toLp h x * g x ∂P = ∫ x, h x * g x ∂P :=
        integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
      rw [hD]
      exact (hasDerivAt_quantile_tiltPath_of_hasDerivAt_cdf hp hF hd hg.aestronglyMeasurable
        (ae_of_all _ hC) hmean).hasDerivWithinAt
  refine ⟨F, hpath, hder, fun ψ' hψ' ↦ ⟨(heff ψ' hψ').symm ▸ hmem.coeFn_toLp, ?_⟩⟩
  rw [heff ψ' hψ', L2.norm_sq_eq_integral_sq_of_ae_eq hmem.coeFn_toLp]
  have hvar := variance_indicator_one (μ := P) (measurableSet_Iic (a := q))
  rw [variance_eq_integral hind.aemeasurable, hI, ← integral_indicator_one measurableSet_Iic,
    hI] at hvar
  simp_rw [h, div_pow, sub_sq_comm p, integral_div, hvar]

/-- **The canonical gradient of the quantile, for a law with a density.** Let `P` be a
probability measure on `ℝ` with a density `dens` that is continuous and positive at
`q = P.quantile p`, `0 < p < 1`. Relative to the path family of bounded tilts, the canonical
gradient of the quantile is `(p - 1{x ≤ q}) / dens q`, with squared norm
`p (1 - p) / dens q ^ 2`. -/
theorem efficientInfluence_quantile_tiltPath (P : Measure ℝ) [IsProbabilityMeasure P]
    (dens : ℝ → ℝ) (hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (dens x)))
    (hdens : AEMeasurable dens) (p : ℝ) (hp : p ∈ Ioo 0 1)
    (hcont : ContinuousAt dens (P.quantile p)) (hpos : 0 < dens (P.quantile p)) :
    ∃ F : PathFamily univ P P
        {c : (ℝ → ℝ) × ℝ // Measurable c.1 ∧ (∀ x, |c.1 x| ≤ c.2) ∧ ∫ x, c.1 x ∂P = 0},
      (∀ i t, F.path i t = tiltPath P i.val.1 i.val.2 t) ∧
      (∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
        (fun i t ↦ WithLp.toLp 2 fun _ ↦ (F.path i t).quantile p) ψ') ∧
      ∀ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
          (fun i t ↦ WithLp.toLp 2 fun _ ↦ (F.path i t).quantile p) ψ' →
        (efficientInfluence F ψ' 0 : ℝ → ℝ) =ᵐ[P]
            (fun x ↦ (p - (Iic (P.quantile p)).indicator 1 x) / dens (P.quantile p)) ∧
          ‖efficientInfluence F ψ' 0‖ ^ 2 = p * (1 - p) / dens (P.quantile p) ^ 2 :=
  efficientInfluence_quantile_tiltPath_of_hasDerivAt_cdf P p hp
    (Probability.hasDerivAt_cdf_of_eq_withDensity_of_nonneg hP hdens hcont hpos.le) hpos

end MeasureTheory.Measure
