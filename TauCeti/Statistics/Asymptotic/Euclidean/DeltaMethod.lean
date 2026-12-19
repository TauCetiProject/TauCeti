/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.IsLittleO
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# The delta method

Let `Tᵢ` be statistics with values in a normed space `E`, defined on probability spaces that may
vary with `i`, and let `rᵢ` be scalar rates with `‖rᵢ‖ → ∞` and `rᵢ (Tᵢ - θ) → Z` in distribution.
If `g : E → F` has Fréchet derivative `D` at `θ`, then `rᵢ (g(Tᵢ) - g(θ)) → D Z` in distribution,
and the linearization error `rᵢ (g(Tᵢ) - g(θ)) - D (rᵢ (Tᵢ - θ))` tends to `0` in probability.
Differentiability is only assumed at the point `θ`, and neither `E` nor `F` is assumed separable
or complete.

A family that converges in distribution is bounded in probability, so the rescaled remainder of
the first-order expansion of `g` at `θ` vanishes in probability
(`TauCeti.tendstoInProbability_pow_smul_of_isLittleO`); the linear term converges by the continuous
mapping theorem, and Slutsky's lemma on varying spaces
(`MeasureTheory.TendstoInDistribution.of_tendstoInProbability_dist`) concludes. When `D = 0` the
limit is the constant `0`, and the second-order delta method
(`TauCeti.tendstoInDistribution_second_order_delta_method`) treats the rate `rᵢ²`.

## Main results

* `HasFDerivAt.tendstoInProbability_smul_sub_sub`: the linearization error tends to `0` in
  probability, for deviations bounded in probability along any filter.
* `HasFDerivAt.tendstoInDistribution_smul_sub`: the delta method for rates `‖rᵢ‖ → ∞` along any
  filter, on varying probability spaces.
* `TauCeti.tendstoInDistribution_delta_method`: both conclusions at the rate `√n` on one
  probability space.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 3.1,
  p. 26.
-/

public section

open Filter MeasureTheory TauCeti
open scoped Topology ENNReal NNReal

section General

variable {ι 𝕜 E F : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} {l : Filter ι} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {g : E → F} {D : E →L[𝕜] F} {θ : E} {r : ι → 𝕜} {T : ∀ i, Ω i → E}

/-- **Linearization in probability.** Let `g` have derivative `D` at `θ`, let `‖rᵢ‖ → ∞`, and let
the rescaled deviations `rᵢ (Tᵢ - θ)` be bounded in probability: for every `γ > 0` some radius `R`
has `μᵢ {‖rᵢ (Tᵢ - θ)‖ ≥ R} ≤ γ` eventually. Then
`rᵢ (g(Tᵢ) - g(θ)) - D (rᵢ (Tᵢ - θ)) → 0` in probability. No measurability is required. -/
theorem HasFDerivAt.tendstoInProbability_smul_sub_sub (hg : HasFDerivAt g D θ)
    (hr : Tendsto (fun i ↦ ‖r i‖) l atTop)
    (hbdd : ∀ γ : ℝ≥0∞, 0 < γ → ∃ R : ℝ≥0, ∀ᶠ i in l, μ i {ω | R ≤ ‖r i • (T i ω - θ)‖₊} ≤ γ) :
    TendstoInProbability μ
      (fun i ω ↦ r i • (g (T i ω) - g θ) - D (r i • (T i ω - θ))) l 0 := by
  have hφ : (fun x ↦ g x - g θ - D (x - θ)) =o[𝓝 θ] fun x ↦ ‖x - θ‖ ^ 1 := by
    simpa only [pow_one] using hg.isLittleO.norm_right
  simpa only [pow_one, smul_sub, map_sub, map_smul] using
    tendstoInProbability_pow_smul_of_isLittleO hr hφ hbdd

/-- **The delta method.** Let `rᵢ (Tᵢ - θ) → Z` in distribution along any filter, on probability
spaces that may vary with `i`, where `‖rᵢ‖ → ∞`. If `g` has derivative `D` at `θ`, and every
`g(Tᵢ)` is almost everywhere measurable, then `rᵢ (g(Tᵢ) - g(θ)) → D Z` in distribution. -/
theorem HasFDerivAt.tendstoInDistribution_smul_sub [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace F] [BorelSpace F]
    (hg : HasFDerivAt g D θ) (hr : Tendsto (fun i ↦ ‖r i‖) l atTop) {Z : Ω' → E}
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) (μ i))
    (hlim : TendstoInDistribution (fun i ω ↦ r i • (T i ω - θ)) l Z μ μ') :
    TendstoInDistribution (fun i ω ↦ r i • (g (T i ω) - g θ)) l (D ∘ Z) μ μ' := by
  refine (hlim.continuous_comp D.continuous).of_tendstoInProbability_dist
    (fun i ↦ ?_) (tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_)
  · exact ((continuous_sub_right (g θ)).const_smul (r i)).measurable.comp_aemeasurable (hgT i)
  · simpa only [dist_eq_norm, sub_zero, norm_norm, Function.comp_apply] using
      tendstoInProbability_iff_dist.1 (hg.tendstoInProbability_smul_sub_sub hr
        fun _ ↦ hlim.exists_measure_nnnorm_ge_le) ε hε

end General

namespace TauCeti

/-- **The delta method at rate `√n`.** Let `√n (Tₙ - θ) → Z` in distribution, and let `g` have
derivative `D` at `θ`, with every `g(Tₙ)` almost everywhere measurable. Then
`√n (g(Tₙ) - g(θ)) → D Z` in distribution, and the linearization error
`√n (g(Tₙ) - g(θ)) - D (√n (Tₙ - θ))` tends to `0` in probability. -/
theorem tendstoInDistribution_delta_method {Ω Ω' E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {T : ℕ → Ω → E} {θ : E} {Z : Ω' → E} {g : E → F}
    (hgT : ∀ n, AEMeasurable (fun ω ↦ g (T n ω)) μ) {D : E →L[ℝ] F} (hg : HasFDerivAt g D θ)
    (hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - θ)) atTop Z
      (fun _ ↦ μ) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (g (T n ω) - g θ)) atTop (D ∘ Z)
        (fun _ ↦ μ) μ' ∧
      TendstoInMeasure μ (fun (n : ℕ) ω ↦
        √(n : ℝ) • (g (T n ω) - g θ) - D (√(n : ℝ) • (T n ω - θ))) atTop (fun _ ↦ 0) := by
  have hr : Tendsto (fun n : ℕ ↦ ‖√(n : ℝ)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact ⟨hg.tendstoInDistribution_smul_sub hr hgT hlim, tendstoInProbability_iff_tendstoInMeasure.1
    (hg.tendstoInProbability_smul_sub_sub hr fun _ ↦ hlim.exists_measure_nnnorm_ge_le)⟩

end TauCeti
