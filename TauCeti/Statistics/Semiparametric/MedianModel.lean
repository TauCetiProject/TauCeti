/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.ContinuousTilts
public import TauCeti.Statistics.Semiparametric.InfluenceFunction
public import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict
import TauCeti.Probability.Cdf.Density
import TauCeti.Statistics.Semiparametric.QuantileFunctional

/-!
# The median model

For `0 < p < 1`, consider the model of all probability measures on `ℝ` with a density that is
continuous on an open neighbourhood of the `p`-quantile and positive at the `p`-quantile. For
`p = 1/2` this is the median model. A bounded continuous tilt `dP_t = (1 + t g) dP` of a law in the
model stays in it for all small `t`: its density `(1 + t g) f` is continuous on the same
neighbourhood `U`, and its `p`-quantile tends to that of `P`, so it lies in `U` at a point where the
density is positive. The bounded continuous mean-zero functions are dense in `L²₀(P)`, so the
canonical gradient of the `p`-quantile in this model is `(p - 1{x ≤ q}) / f(q)`, with
`q = P.quantile p`, the same as in the nonparametric model.

Continuity of the density at the quantile alone would not define a model with this property, since
a tilt can move the quantile onto a point of discontinuity.

## Main definitions

* `MeasureTheory.Measure.quantileDensityModel p`: the model above.

## Main results

* `MeasureTheory.Measure.eventually_tiltPath_mem_quantileDensityModel`: the tilts of a law in the
  model, in a bounded mean-zero direction that is continuous near the quantile, stay in the model
  for all small `t`.
* `MeasureTheory.Measure.efficientInfluence_quantile_quantileDensityModel`: relative to the bounded
  continuous tilts, the `p`-quantile is pathwise differentiable, with canonical gradient
  `(p - 1{x ≤ q}) / f(q)` of squared norm `p (1 - p) / f(q)²`.
* `MeasureTheory.Measure.efficientInfluence_median`: the case `p = 1/2`, with squared norm
  `1 / (4 f(m)²)` at the median `m`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.3,
  pp. 362–368, for tangent sets, efficient influence functions and bounded tilts.
-/

public section

noncomputable section

open Filter Set Topology TauCeti ProbabilityTheory
open scoped BoundedContinuousFunction InnerProductSpace

namespace MeasureTheory.Measure

variable {P : Measure ℝ} {p : ℝ}

/-- For `0 < p < 1`, the model of the probability measures on `ℝ` with a measurable density that is
continuous at every point near the `p`-quantile and positive at the `p`-quantile; for other `p` the
model is empty. For `p = 1/2` this is the *median model*. -/
def quantileDensityModel (p : ℝ) : Set (Measure ℝ) :=
  {Q | p ∈ Ioo 0 1 ∧ IsProbabilityMeasure Q ∧ ∃ d : ℝ → ℝ, Measurable d ∧
    Q = volume.withDensity (fun x ↦ ENNReal.ofReal (d x)) ∧
      (∀ᶠ y in 𝓝 (Q.quantile p), ContinuousAt d y) ∧ 0 < d (Q.quantile p)}

theorem mem_quantileDensityModel_iff :
    P ∈ quantileDensityModel p ↔
      p ∈ Ioo 0 1 ∧ IsProbabilityMeasure P ∧ ∃ d : ℝ → ℝ, Measurable d ∧
        P = volume.withDensity (fun x ↦ ENNReal.ofReal (d x)) ∧
          (∀ᶠ y in 𝓝 (P.quantile p), ContinuousAt d y) ∧ 0 < d (P.quantile p) :=
  (Iff.rfl)

/-- A law is in the model exactly when `0 < p < 1` and it is a probability measure with a measurable
density that is continuous on some open neighbourhood of the `p`-quantile and positive at the
`p`-quantile. -/
theorem mem_quantileDensityModel_iff_exists_isOpen :
    P ∈ quantileDensityModel p ↔
      p ∈ Ioo 0 1 ∧ IsProbabilityMeasure P ∧ ∃ d : ℝ → ℝ, Measurable d ∧
        P = volume.withDensity (fun x ↦ ENNReal.ofReal (d x)) ∧ ∃ V : Set ℝ, IsOpen V ∧
          P.quantile p ∈ V ∧ ContinuousOn d V ∧ 0 < d (P.quantile p) := by
  rw [mem_quantileDensityModel_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun d ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨hc, hd⟩ ↦ ?_, fun ⟨V, hV, hq, hc, hd⟩ ↦ ⟨?_, hd⟩⟩
  · obtain ⟨V, hVc, hV, hq⟩ := eventually_nhds_iff.mp hc
    exact ⟨V, hV, hq, fun y hy ↦ (hVc y hy).continuousWithinAt, hd⟩
  · filter_upwards [hV.mem_nhds hq] with y hy using hc.continuousAt (hV.mem_nhds hy)

/-- For `0 < p < 1`, a probability measure is in the model as soon as some density of it is
continuous at every point near the `p`-quantile and positive at the `p`-quantile; this density need
not be measurable. -/
theorem mem_quantileDensityModel_of_eventually_continuousAt [IsProbabilityMeasure P]
    (hp : p ∈ Ioo 0 1) {d : ℝ → ℝ} (hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (d x)))
    (hc : ∀ᶠ y in 𝓝 (P.quantile p), ContinuousAt d y) (hd : 0 < d (P.quantile p)) :
    P ∈ quantileDensityModel p := by
  obtain ⟨f, hf, hfd, hfP⟩ :=
    exists_measurable_eventuallyEq_withDensity_ofReal_eq (μ := volume) hc
  refine mem_quantileDensityModel_iff.mpr ⟨hp, inferInstance, f, hf, hP.trans hfP.symm, ?_,
    hfd.self_of_nhds ▸ hd⟩
  filter_upwards [hc, hfd.eventuallyEq_nhds] with y hy hfy using hy.congr_of_eventuallyEq hfy

/-- **Bounded tilts stay in the model.** Let `P` be in `quantileDensityModel p`, with
`p`-quantile `q`. If `|g| ≤ C` almost everywhere, `∫ g dP = 0`, and `g` is continuous at every point
near `q`, then the bounded tilt `dP_t = (1 + t g) dP` is in the model for all small `t`, positive or
negative. -/
theorem eventually_tiltPath_mem_quantileDensityModel (hP : P ∈ quantileDensityModel p)
    {g : ℝ → ℝ} {C : ℝ} (hg : AEStronglyMeasurable g P)
    (hC : ∀ᵐ x ∂P, |g x| ≤ C) (hmean : ∫ x, g x ∂P = 0)
    (hgc : ∀ᶠ y in 𝓝 (P.quantile p), ContinuousAt g y) :
    ∀ᶠ t in 𝓝 0, tiltPath P g C t ∈ quantileDensityModel p := by
  obtain ⟨hp, _, d, hdm, hPd, hdc, hd⟩ := mem_quantileDensityModel_iff.mp hP
  -- the quantile of the tilt tends to the quantile of `P`
  have hq : Tendsto (fun t ↦ (tiltPath P g C t).quantile p) (𝓝 0) (𝓝 (P.quantile p)) := by
    simpa only [tiltPath_zero_right] using (hasDerivAt_quantile_tiltPath P d hPd hdm.aemeasurable p
      hp hdc.self_of_nhds hd g hg C hC hmean).continuousAt.tendsto
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * C < 1 :=
    (eventually_cdf_tiltPath hg hC hmean).mono fun _ ht ↦ ht.1
  have hgpos : ∀ᶠ t in 𝓝 0, 0 < 1 + t * g ((tiltPath P g C t).quantile p) := by
    have h : Tendsto (fun t ↦ 1 + t * g ((tiltPath P g C t).quantile p)) (𝓝 0)
        (𝓝 (1 + 0 * g (P.quantile p))) :=
      (tendsto_id.mul (hgc.self_of_nhds.tendsto.comp hq)).const_add 1
    exact h.eventually (lt_mem_nhds (by simp))
  filter_upwards [hsmall, hgpos, hq.eventually (hdc.self_of_nhds.tendsto.eventually_const_lt hd),
    hq.eventually hdc.eventually_nhds, hq.eventually hgc.eventually_nhds]
    with t ht hgt hdt hdct hgct
  have := isProbabilityMeasure_tiltPath hg hC hmean t
  refine mem_quantileDensityModel_of_eventually_continuousAt hp
    (d := fun x ↦ max (d x) 0 * (1 + t * g x)) ?_ ?_ (mul_pos (lt_max_of_lt_left hdt) hgt)
  · have h1 : AEMeasurable (fun x ↦ ENNReal.ofReal (1 + t * g x)) P :=
      ((hg.aemeasurable.const_mul t).const_add 1).ennreal_ofReal
    rw [hPd] at h1
    ext s hs
    rw [tiltPath_of_lt ht, withDensity_apply _ hs, withDensity_apply _ hs, hPd,
      setLIntegral_withDensity_eq_lintegral_mul₀' hdm.ennreal_ofReal.aemeasurable h1 hs]
    simp only [Pi.mul_apply, ENNReal.ofReal_mul (le_max_right _ (0 : ℝ)), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, zero_le, max_eq_left]
  · filter_upwards [hdct, hgct] with y hdy hgy
    exact (hdy.max continuousAt_const).mul ((hgy.const_mul t).const_add 1)

/-- **The canonical gradient of the quantile among laws with a density continuous near it.** Let
`P` be a probability measure on `ℝ` with a density `dens` that is continuous at every point near
`q = P.quantile p`, `0 < p < 1`, and positive at `q`. The tilts `dP_t = (1 + t g) dP` in the bounded
continuous directions `g` with `∫ g dP = 0` form a path family in `quantileDensityModel p` along
which the `p`-quantile is pathwise differentiable. The canonical gradient of every pathwise
derivative is `(p - 1{x ≤ q}) / dens q`, with squared norm `p (1 - p) / dens q ^ 2`. -/
theorem efficientInfluence_quantile_quantileDensityModel (P : Measure ℝ) [IsProbabilityMeasure P]
    (dens : ℝ → ℝ) (hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (dens x)))
    (hp : p ∈ Ioo 0 1) (hcont : ∀ᶠ y in 𝓝 (P.quantile p), ContinuousAt dens y)
    (hpos : 0 < dens (P.quantile p)) :
    ∃ F : PathFamily (quantileDensityModel p) P P {g : ℝ →ᵇ ℝ // ∫ x, g x ∂P = 0},
      (∀ i t, F.path i t = tiltPath P i.val ‖i.val‖ t) ∧
      (∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
        (fun i t ↦ WithLp.toLp 2 fun _ ↦ (F.path i t).quantile p) ψ') ∧
      ∀ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
          (fun i t ↦ WithLp.toLp 2 fun _ ↦ (F.path i t).quantile p) ψ' →
        (efficientInfluence F ψ' 0 : ℝ → ℝ) =ᵐ[P]
            (fun x ↦ (p - (Iic (P.quantile p)).indicator 1 x) / dens (P.quantile p)) ∧
          ‖efficientInfluence F ψ' 0‖ ^ 2 = p * (1 - p) / dens (P.quantile p) ^ 2 := by
  have hmem := mem_quantileDensityModel_of_eventually_continuousAt hp hP hcont hpos
  -- a measurable density gives the derivative of the distribution function at the quantile
  have hF : HasDerivAt (cdf P) (dens (P.quantile p)) (P.quantile p) := by
    obtain ⟨f, hf, hfd, hfP⟩ :=
      exists_measurable_eventuallyEq_withDensity_ofReal_eq (μ := volume) hcont
    rw [← hfd.self_of_nhds] at hpos ⊢
    exact Probability.hasDerivAt_cdf_of_eq_withDensity_of_nonneg (hP.trans hfP.symm) hf.aemeasurable
      (hcont.self_of_nhds.congr_of_eventuallyEq hfd) hpos.le
  -- the canonical gradient `φ` in the nonparametric model
  obtain ⟨F₀, -, ⟨ψ₀, hψ₀⟩, h₀⟩ :=
    efficientInfluence_quantile_tiltPath_of_hasDerivAt_cdf P p hp hF hpos
  obtain ⟨hφ, hnorm⟩ := h₀ ψ₀ hψ₀
  set φ := efficientInfluence F₀ ψ₀ 0
  let F := PathFamily.continuousTilts (P := P) (𝓜 := quantileDensityModel p) fun g hg ↦
    (eventually_tiltPath_mem_quantileDensityModel hmem g.continuous.aestronglyMeasurable
      (ae_of_all _ g.norm_coe_le_norm) hg
      (Eventually.of_forall fun _ ↦ g.continuous.continuousAt)).filter_mono nhdsWithin_le_nhds
  have hφF : φ ∈ F.tangentSpace := by
    rw [← ClosedSubmodule.mem_toSubmodule_iff, PathFamily.toSubmodule_tangentSpace_continuousTilts]
    exact F₀.tangentSpace_le_meanZeroL2 (efficientInfluence_mem F₀ ψ₀ 0)
  obtain ⟨hder, heff⟩ := F.efficientInfluence_eq_of_hasDerivWithinAt
    (value := fun i t ↦ (F.path i t).quantile p) hφF fun g ↦ by
      have hin : ⟪φ, F.score g⟫_ℝ =
          ∫ x, (p - (Iic (P.quantile p)).indicator 1 x) / dens (P.quantile p) * g.val x ∂P := by
        rw [L2.inner_eq_integral_mul (PathFamily.continuousTilts_score _ g)]
        exact integral_congr_ae (hφ.mono fun x hx ↦ by simp only [hx])
      rw [hin]
      simp_rw [F, PathFamily.continuousTilts_path]
      exact (hasDerivAt_quantile_tiltPath_of_hasDerivAt_cdf hp hF hpos
        g.val.continuous.aestronglyMeasurable (ae_of_all _ g.val.norm_coe_le_norm)
        g.property).hasDerivWithinAt
  exact ⟨F, PathFamily.continuousTilts_path _, hder,
    fun ψ' hψ' ↦ (heff ψ' hψ').symm ▸ ⟨hφ, hnorm⟩⟩

/-- **The canonical gradient of the median** in the median model. Let `P` be a probability measure
on `ℝ` with a density `dens` that is continuous on an open neighbourhood `U` of the median `m` of
`P` and positive at `m`. The tilts `dP_t = (1 + t g) dP` in the bounded continuous directions `g`
with `∫ g dP = 0` form a path family in the median model along which the median is pathwise
differentiable. The canonical gradient of every pathwise derivative is `(1/2 - 1{x ≤ m}) / dens m`,
with squared norm `1 / (4 dens m ^ 2)`. -/
theorem efficientInfluence_median (P : Measure ℝ) [IsProbabilityMeasure P] (dens : ℝ → ℝ)
    (hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (dens x))) (U : Set ℝ) (hU : IsOpen U)
    (hmU : P.quantile (1 / 2) ∈ U) (hcont : ContinuousOn dens U)
    (hpos : 0 < dens (P.quantile (1 / 2))) :
    ∃ F : PathFamily (quantileDensityModel (1 / 2)) P P {g : ℝ →ᵇ ℝ // ∫ x, g x ∂P = 0},
      (∀ i t, F.path i t = tiltPath P i.val ‖i.val‖ t) ∧
      (∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
        (fun i t ↦ WithLp.toLp 2 fun _ ↦ (F.path i t).quantile (1 / 2)) ψ') ∧
      ∀ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F
          (fun i t ↦ WithLp.toLp 2 fun _ ↦ (F.path i t).quantile (1 / 2)) ψ' →
        (efficientInfluence F ψ' 0 : ℝ → ℝ) =ᵐ[P] (fun x ↦
          (1 / 2 - (Iic (P.quantile (1 / 2))).indicator 1 x) / dens (P.quantile (1 / 2))) ∧
        ‖efficientInfluence F ψ' 0‖ ^ 2 = (4 * dens (P.quantile (1 / 2)) ^ 2)⁻¹ := by
  obtain ⟨F, hpath, hder, heff⟩ := efficientInfluence_quantile_quantileDensityModel P dens hP
    (p := 1 / 2) (by norm_num) (eventually_nhds_iff.mpr
      ⟨U, fun y hy ↦ hcont.continuousAt (hU.mem_nhds hy), hU, hmU⟩) hpos
  refine ⟨F, hpath, hder, fun ψ' hψ' ↦ ⟨(heff ψ' hψ').1, (heff ψ' hψ').2.trans ?_⟩⟩
  rw [mul_inv, div_eq_mul_inv]
  norm_num

end MeasureTheory.Measure
