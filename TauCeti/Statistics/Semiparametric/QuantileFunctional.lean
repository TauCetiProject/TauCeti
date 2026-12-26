/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.MeanFunctional
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Calculus.Deriv.Crossing
import TauCeti.Probability.Cdf.Density

/-!
# The quantile functional along bounded tilts

Let `P` be a probability measure on `ℝ` with distribution function `F`, `0 < p < 1`, and
`q = P.quantile p`. Along the bounded tilt `dP_t = (1 + t g) dP` in a bounded mean-zero direction
`g`, the distribution function is `F_t(x) = F(x) + t ∫_{x' ≤ x} g dP` for small `t`. Suppose that
`F` has a positive derivative `d` at `q`; atoms of `P` away from `q` are allowed. Then the quantile
`q_t` of `P_t` tends to `q`, and `F_t` is at least `p` at `q_t` and below `p` left of `q_t`. Writing
`F(y) - p = (y - q) · slope F q y`, with the slope tending to `d`, this squeezes `(q_t - q) / t`
towards `-∫_{x ≤ q} g dP / d = ∫ (p - 1{x ≤ q}) / d · g dP`, the derivative of `q_t` at `t = 0`.
Hence the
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

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.3 and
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
  have h := integral_tiltPath_of_lt ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
    hg hC ht (f := (Iic x).indicator fun _ ↦ 1)
  simp only [← indicator_mul_left, one_mul, integral_indicator measurableSet_Iic,
    setIntegral_const, smul_eq_mul, mul_one] at h
  rw [cdf_eq_real, cdf_eq_real, h]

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

/-- **The tilted distribution function crosses `p` at the tilted quantile.** Near `t = 0`, the
distribution function `F_t = F + t ∫_{x ≤ ·} g dP` of the bounded tilt `P_t` is at least `p` at the
quantile `q_t = P_t.quantile p`, `0 < p < 1`, and below `p` at every point left of `q_t`. -/
theorem eventually_cdf_bounds_quantile_tiltPath [IsProbabilityMeasure P] (hp : p ∈ Ioo 0 1)
    (hg : AEStronglyMeasurable g P) (hC : ∀ᵐ x ∂P, |g x| ≤ C) (hmean : ∫ x, g x ∂P = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      p ≤ cdf P ((tiltPath P g C t).quantile p) +
          t * ∫ x in Iic ((tiltPath P g C t).quantile p), g x ∂P ∧
        ∀ y < (tiltPath P g C t).quantile p, cdf P y + t * ∫ x in Iic y, g x ∂P < p := by
  filter_upwards [eventually_cdf_tiltPath hg hC hmean] with t ⟨_, hcdf⟩
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [← hcdf]
    exact le_cdf_quantile _ hp.2
  · rw [← hcdf]
    exact ((tiltPath P g C t).lt_quantile_iff hp.1 hp.2).1 hy

/-- For an integrable `g` with `∫ g dP = 0`, the integral `∫ (p - 1{x ≤ q}) / d · g dP` equals
`-∫_{x ≤ q} g dP / d`. -/
theorem integral_sub_indicator_div_mul_eq (hgi : Integrable g P)
    (hmean : ∫ x, g x ∂P = 0) (q d : ℝ) :
    ∫ x, (p - (Iic q).indicator 1 x) / d * g x ∂P = -(∫ x in Iic q, g x ∂P) / d := by
  have h (x : ℝ) : (p - (Iic q).indicator 1 x) / d * g x =
      p / d * g x - (Iic q).indicator g x / d := by
    rcases em (x ∈ Iic q) with hx | hx <;>
      simp only [indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, Pi.one_apply] <;>
      ring
  simp_rw [h]
  rw [integral_sub (hgi.const_mul _) ((hgi.indicator measurableSet_Iic).div_const _),
    integral_const_mul, integral_div, integral_indicator measurableSet_Iic, hmean]
  ring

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
  set Q := fun t ↦ (tiltPath P g C t).quantile p
  set G := fun y ↦ ∫ x in Iic y, g x ∂P
  have hq0 : P {q} = 0 := (continuousAt_cdf_iff P q).1 hF.continuousAt
  -- the tilted quantiles tend to `q`: the tilted cdfs converge pointwise and `cdf P` crosses `p`
  have hQ : Tendsto Q (𝓝 0) (𝓝 q) := by
    have hlim (y : ℝ) : Tendsto (fun t ↦ cdf (tiltPath P g C t) y) (𝓝 0) (𝓝 (cdf P y)) := by
      have h : Tendsto (fun t : ℝ ↦ cdf P y + t * ∫ x in Iic y, g x ∂P) (𝓝 0) (𝓝 (cdf P y)) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const _).const_add (cdf P y)
      exact h.congr' ((eventually_cdf_tiltPath hg hC hmean).mono fun t ht ↦ (ht.2 y).symm)
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [(hlim a).eventually (gt_mem_nhds ((P.lt_quantile_iff hp.1 hp.2).1 ha))]
        with t ht using ((tiltPath P g C t).lt_quantile_iff hp.1 hp.2).2 ht
    -- Just right of `q` the slope of `cdf P` is positive, so `cdf P` exceeds `p` somewhere in
    -- `(q, b)`.
    have hslope : ∀ᶠ y in 𝓝[>] q, 0 < dslope (cdf P) q y :=
      nhdsWithin_le_nhds <| (continuousAt_dslope_same.2 hF.differentiableAt).eventually
        (lt_mem_nhds (by rwa [dslope_same, hF.deriv]))
    obtain ⟨c, hcpos, hc⟩ := (hslope.and (Ioo_mem_nhdsGT hb)).exists
    have hpc : p < cdf P c := by
      have h := sub_smul_dslope (cdf P) q c
      rw [smul_eq_mul] at h
      linarith [mul_pos (sub_pos.2 hc.1) hcpos, le_cdf_quantile P hp.2]
    filter_upwards [(hlim c).eventually (lt_mem_nhds hpc)] with t ht
    exact (((tiltPath P g C t).quantile_le_iff hp.1 hp.2).2 ht.le).trans_lt hc.2
  -- `G = (F_{t₀} - F) / t₀` for a small `t₀ ≠ 0`, and `P_{t₀}` has no atom at `q`
  have hGc : ContinuousAt G q := by
    obtain ⟨t₀, ⟨ht₀, hcdf⟩, h0 : t₀ ≠ 0⟩ := (((eventually_cdf_tiltPath hg hC hmean).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    have := isProbabilityMeasure_tiltPath hg hC hmean t₀
    have hc := (continuousAt_cdf_iff (tiltPath P g C t₀) q).2 (by
      rw [tiltPath_of_lt ht₀]; exact withDensity_absolutelyContinuous _ _ hq0)
    refine ((hc.sub hF.continuousAt).div_const t₀).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply, hcdf, add_sub_cancel_left, mul_div_cancel_left₀ _ h0, G]
  have hFq : cdf P q = p := cdf_quantile' P hp.1 hp.2 hq0
  rw [integral_sub_indicator_div_mul_eq (Integrable.of_bound hg C (by simpa using hC)) hmean]
  refine hF.hasDerivAt_crossing hd hGc hQ ?_ ?_ <;>
    filter_upwards [eventually_cdf_bounds_quantile_tiltPath hp hg hC hmean] with t ht <;>
    rw [hFq]
  exacts [ht.1, ht.2]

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
    (Probability.hasDerivAt_cdf_of_eq_withDensity_of_pos hP hdens hcont hpos) hpos hg hC hmean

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
  have hcdf : P.real (Iic q) = p := by
    rw [← cdf_eq_real, cdf_quantile' P hp.1 hp.2 ((continuousAt_cdf_iff P q).1 hF.continuousAt)]
  have hφ : hmem.toLp h ∈ P.meanZeroL2 ℝ := by
    refine mem_meanZeroL2_iff.2 ((integral_congr_ae hmem.coeFn_toLp).trans ?_)
    rw [integral_div, integral_sub (integrable_const p) hind,
      integral_indicator_one measurableSet_Iic, hcdf, integral_const, probReal_univ, one_smul,
      sub_self, zero_div]
  obtain ⟨F, hpath, hder, heff⟩ := efficientInfluence_eq_of_hasDerivWithinAt_tiltPath P
    (fun Q ↦ Q.quantile p) hφ fun g C hg hC hmean ↦ by
      have hD : ∫ x, hmem.toLp h x * g x ∂P = ∫ x, h x * g x ∂P :=
        integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
      rw [hD]
      exact (hasDerivAt_quantile_tiltPath_of_hasDerivAt_cdf hp hF hd hg.aestronglyMeasurable
        (ae_of_all _ hC) hmean).hasDerivWithinAt
  refine ⟨F, hpath, hder, fun ψ' hψ' ↦ ⟨(heff ψ' hψ').symm ▸ hmem.coeFn_toLp, ?_⟩⟩
  -- `h² = (p² + (1 - 2p) 1{x ≤ q}) / d²`, whose integral is `p (1 - p) / d²`
  have hsq (x : ℝ) : h x * h x = (p ^ 2 + (1 - 2 * p) * (Iic q).indicator 1 x) / d ^ 2 := by
    rcases em (x ∈ Iic q) with hx | hx <;>
      simp only [h, indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, Pi.one_apply] <;>
      ring
  rw [heff ψ' hψ', ← real_inner_self_eq_norm_sq, L2.inner_def,
    integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by rw [hx, Real.inner_apply, hsq]),
    integral_div, integral_add (integrable_const _) (hind.const_mul _), integral_const_mul,
    integral_indicator_one measurableSet_Iic, hcdf, integral_const, probReal_univ, one_smul]
  ring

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
    (Probability.hasDerivAt_cdf_of_eq_withDensity_of_pos hP hdens hcont hpos) hpos

end MeasureTheory.Measure
