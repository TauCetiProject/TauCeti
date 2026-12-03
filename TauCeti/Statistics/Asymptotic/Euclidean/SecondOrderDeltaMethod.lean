/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# The second-order delta method

Let `Tᵢ` be statistics with values in a real normed space `E`, and let `rᵢ → ∞` be rates with
`rᵢ (Tᵢ - θ) → Z` in distribution. The first-order delta method gives the limit law
`Dg(θ) Z` of `rᵢ (g(Tᵢ) - g(θ))` for a map `g` differentiable at `θ`. When `Dg(θ) = 0` that limit
is degenerate, and the right scale is `rᵢ²`: if `g` is differentiable near `θ` and its derivative
has derivative `D₂` at `θ`, then `rᵢ² (g(Tᵢ) - g(θ)) → ½ D₂(Z, Z)` in distribution.

The proof expands `g` to second order at `θ` with Peano remainder
(`TauCeti.isLittleO_sub_taylor_two_of_hasFDerivAt`). Since `rᵢ (Tᵢ - θ)` converges in
distribution it is bounded in probability, so the rescaled remainder tends to `0` in probability.
The quadratic term converges by the continuous mapping theorem, and Slutsky's lemma
(`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`) concludes.

A typical use is a statistic `g(Mₙ)` of a sample mean `Mₙ` whose gradient vanishes at the
true mean, such as `n Mₙ²` at mean `0`, whose limit is a multiple of a chi-squared law.

## Main results

* `TauCeti.tendstoInDistribution_sq_smul_sub_of_fderiv_eq_zero`: the second-order delta method
  for rates `rᵢ → ∞` along a countably generated filter.
* `TauCeti.tendstoInDistribution_second_order_delta_method`: the case `rₙ = √n`, in which
  `n (g(Tₙ) - g(θ)) → ½ D₂(Z, Z)`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 3.1
  and Section 3.4.
-/

public section

open Filter MeasureTheory Asymptotics
open scoped Topology ENNReal NNReal

namespace TauCeti

variable {ι Ω Ω' E F : Type*} {l : Filter ι} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `φ(x) = o(‖x - θ‖²)` at `θ` and the rescaled deviations `rᵢ (Tᵢ - θ)` are bounded in
probability, with `rᵢ → ∞`, then `rᵢ² φ(Tᵢ) → 0` in probability. -/
private theorem tendstoInMeasure_sq_smul_of_isLittleO {r : ι → ℝ} (hr : Tendsto r l atTop)
    {T : ι → Ω → E} {θ : E} {φ : E → F} (hφ : φ =o[𝓝 θ] fun x ↦ ‖x - θ‖ ^ 2)
    (hbdd : ∀ γ : ℝ≥0∞, 0 < γ → ∃ R : ℝ≥0, ∀ᶠ i in l, μ {ω | R ≤ ‖r i • (T i ω - θ)‖₊} ≤ γ) :
    TendstoInMeasure μ (fun i ω ↦ r i ^ 2 • φ (T i ω)) l 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun γ hγ ↦ ?_
  obtain ⟨R, hR⟩ := hbdd γ hγ
  have hη : 0 < ε / ((R : ℝ) ^ 2 + 1) := by positivity
  obtain ⟨δ, hδ, hφδ⟩ := Metric.eventually_nhds_iff.1 (hφ.bound hη)
  filter_upwards [hR, hr.eventually_gt_atTop (R / δ), hr.eventually_gt_atTop 0]
    with i hi hrR hr0
  refine le_trans (measure_mono fun ω hω ↦ ?_) hi
  -- Off the event `‖rᵢ (Tᵢ - θ)‖ ≥ R`, the point `Tᵢ` is within `δ` of `θ`, where
  -- `‖rᵢ² φ(Tᵢ)‖ ≤ η ‖rᵢ (Tᵢ - θ)‖² < ε`.
  by_contra hlt
  have hlt : ‖r i • (T i ω - θ)‖ < R := by simpa [← NNReal.coe_lt_coe] using hlt
  rw [norm_smul, Real.norm_of_nonneg hr0.le] at hlt
  have hTδ : dist (T i ω) θ < δ := by
    rw [dist_eq_norm]
    rw [div_lt_iff₀ hδ] at hrR
    nlinarith [norm_nonneg (T i ω - θ)]
  have hle := hφδ hTδ
  have hR0 : 0 ≤ r i * ‖T i ω - θ‖ := by positivity
  have hsq : (r i * ‖T i ω - θ‖) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ hR0 hlt.le 2
  have hω' : ε ≤ r i ^ 2 * ‖φ (T i ω)‖ := by
    simpa [norm_smul, Real.norm_of_nonneg (sq_nonneg (r i))] using hω
  rw [norm_pow, norm_norm] at hle
  have hlt' : (ε / ((R : ℝ) ^ 2 + 1)) * (R : ℝ) ^ 2 < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith [sq_nonneg (r i)]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [MeasurableSpace E]
  [OpensMeasurableSpace E] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- **The second-order delta method.** Let `rᵢ → ∞` along a countably generated filter, and let
`rᵢ (Tᵢ - θ) → Z` in distribution. If `g` is differentiable near `θ` with `Dg(θ) = 0`, and its
derivative has derivative `D₂` at `θ`, then `rᵢ² (g(Tᵢ) - g(θ)) → ½ D₂(Z, Z)` in distribution. -/
theorem tendstoInDistribution_sq_smul_sub_of_fderiv_eq_zero [l.IsCountablyGenerated]
    {r : ι → ℝ} (hr : Tendsto r l atTop) {T : ι → Ω → E} {θ : E} {Z : Ω' → E} {g : E → F}
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) μ)
    (hdiff : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ g x) (h0 : fderiv ℝ g θ = 0)
    {D₂ : E →L[ℝ] E →L[ℝ] F} (hD₂ : HasFDerivAt (fderiv ℝ g) D₂ θ)
    (hlim : TendstoInDistribution (fun i ω ↦ r i • (T i ω - θ)) l Z (fun _ ↦ μ) μ') :
    TendstoInDistribution (fun i ω ↦ r i ^ 2 • (g (T i ω) - g θ)) l
      (fun ω' ↦ (2 : ℝ)⁻¹ • D₂ (Z ω') (Z ω')) (fun _ ↦ μ) μ' := by
  have hφ := isLittleO_sub_taylor_two_of_hasFDerivAt (hdiff.mono fun x hx ↦ hx.hasFDerivAt) hD₂
  simp only [h0, zero_apply, sub_zero] at hφ
  -- Convergence in distribution makes the rescaled deviations bounded in probability.
  have hbdd : ∀ γ : ℝ≥0∞, 0 < γ →
      ∃ R : ℝ≥0, ∀ᶠ i in l, μ {ω | R ≤ ‖r i • (T i ω - θ)‖₊} ≤ γ := by
    intro γ hγ
    obtain ⟨R, hR⟩ :=
      ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto hlim.tendsto 0 hγ
    refine ⟨R, hR.mono fun i hi ↦ ?_⟩
    rw [Measure.coe_toProbabilityMeasure,
      Measure.map_apply_of_aemeasurable (hlim.forall_aemeasurable i)
        (measurableSet_le measurable_const (by fun_prop))] at hi
    simpa only [Set.preimage_ofPred_eq, nnDist_zero_left] using hi
  refine tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun i ω ↦ (2 : ℝ)⁻¹ • D₂ (r i • (T i ω - θ)) (r i • (T i ω - θ))) _ _
    (hlim.continuous_comp (g := fun z ↦ (2 : ℝ)⁻¹ • D₂ z z) (by fun_prop)) ?_
    fun i ↦ ((hgT i).sub_const _).const_smul _
  have hrem : ((fun i ω ↦ r i ^ 2 • (g (T i ω) - g θ)) -
      fun i ω ↦ (2 : ℝ)⁻¹ • D₂ (r i • (T i ω - θ)) (r i • (T i ω - θ))) =
      fun i ω ↦ r i ^ 2 • (g (T i ω) - g θ - (2 : ℝ)⁻¹ • D₂ (T i ω - θ) (T i ω - θ)) := by
    ext i ω
    simp only [Pi.sub_apply, map_smul, smul_apply]
    module
  rw [hrem]
  exact tendstoInMeasure_sq_smul_of_isLittleO hr hφ hbdd

/-- **The second-order delta method at rate `√n`.** If `√n (Tₙ - θ) → Z` in distribution, `g` is
differentiable near `θ` with `Dg(θ) = 0`, and its derivative has derivative `D₂` at `θ`, then
`n (g(Tₙ) - g(θ)) → ½ D₂(Z, Z)` in distribution. -/
theorem tendstoInDistribution_second_order_delta_method {T : ℕ → Ω → E} {θ : E} {Z : Ω' → E}
    {g : E → F} (hgT : ∀ n, AEMeasurable (fun ω ↦ g (T n ω)) μ)
    (hdiff : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ g x) (h0 : fderiv ℝ g θ = 0)
    {D₂ : E →L[ℝ] E →L[ℝ] F} (hD₂ : HasFDerivAt (fderiv ℝ g) D₂ θ)
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - θ)) atTop Z
      (fun _ ↦ μ) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) • (g (T n ω) - g θ)) atTop
      (fun ω' ↦ (2 : ℝ)⁻¹ • D₂ (Z ω') (Z ω')) (fun _ ↦ μ) μ' := by
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [Nat.cast_nonneg, Real.sq_sqrt] using
    tendstoInDistribution_sq_smul_sub_of_fderiv_eq_zero hr hgT hdiff h0 hD₂ hlim

end TauCeti
