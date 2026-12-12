/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.WithDensity.Mode
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Statistics.Bayes.Posterior
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The posterior of a Gaussian prior in finite dimension and its modes

For the Gaussian prior `N(m, C)` on `ℝⁿ` with positive definite covariance `C` and a continuous
potential `Φ(·; y)` with the lower bound `Φ(u; y) ≥ M(ε) - ε ‖u‖²` for every `ε > 0`, the
posterior `μʸ` has the Lebesgue density `k exp(-I(u))` with `k > 0` and the Onsager–Machlup
functional `I(u) = ½ ⟪u - m, C⁻¹ (u - m)⟫ + Φ(u; y)`. The evidence is finite by Fernique's
theorem for the prior and the lower bound on `Φ`. The density is continuous, so the modes of the
posterior (`MeasureTheory.Measure.IsMode`) are exactly the minimizers of `I`: the maximum a
posteriori estimators.

## Main results

* `TauCeti.bayesPosterior_multivariateGaussian_eq_withDensity`: the posterior has Lebesgue
  density `k exp(-I)` with `k > 0` for a measurable potential with the stated lower bound.
* `TauCeti.bayesPosterior_isMode_iff`: for continuous `Φ(·; y)`, the posterior has Lebesgue
  density `k exp(-I)` with `k > 0`, and its modes are the minimizers of `I`.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  (2.10)–(2.12), p. 460, and §5.3, p. 513.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]

/-- The posterior of a Gaussian prior with positive definite covariance has Lebesgue density
`k exp(-I)` for some `k > 0`, where `I(u) = ½ ⟪u - m, C⁻¹ (u - m)⟫ + Φ(u; y)`, provided the
potential is measurable and bounded below by `M(ε) - ε ‖u‖²` for every `ε > 0`. -/
theorem bayesPosterior_multivariateGaussian_eq_withDensity (C : Matrix ι ι ℝ) (hC : C.PosDef)
    (m : EuclideanSpace ℝ ι) (Φ : EuclideanSpace ℝ ι → Y → ℝ) (y : Y)
    (hΦ : Measurable fun u ↦ Φ u y) (hlow : ∀ ε > 0, ∃ M, ∀ u, M - ε * ‖u‖ ^ 2 ≤ Φ u y) :
    ∃ k : ℝ, 0 < k ∧ bayesPosterior (multivariateGaussian m C) Φ y =
      volume.withDensity (fun u ↦ ENNReal.ofReal
        (k * Real.exp (-(⟪u - m, (C⁻¹).toEuclideanLin (u - m)⟫ / 2 + Φ u y)))) := by
  have hμ₀ : ∃ α > 0,
      ∫⁻ u, ENNReal.ofReal (Real.exp (α * ‖u‖ ^ 2)) ∂(multivariateGaussian m C) ≠ ∞ := by
    obtain ⟨α, hα, hint⟩ := IsGaussian.exists_integrable_exp_sq (multivariateGaussian m C)
    exact ⟨α, hα, hint.lintegral_lt_top.ne⟩
  obtain ⟨hZ₀, hZ, -⟩ := bayesPosterior_isProbabilityMeasure _ hμ₀ Φ y hΦ hlow
  set Z := evidence (multivariateGaussian m C) Φ y with hZdef
  have hz : 0 < Z.toReal := ENNReal.toReal_pos hZ₀.ne' hZ
  have hc : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) := by
    have := hC.det_pos
    positivity
  refine ⟨Z.toReal⁻¹ * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)),
    by positivity, ?_⟩
  rw [bayesPosterior_def, ← hZdef, multivariateGaussian_eq_withDensity hC,
    ← withDensity_mul _ (measurable_multivariateGaussianPDF m C)
      (measurable_likelihood hΦ),
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hZ₀.ne')]
  refine withDensity_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, multivariateGaussianPDF_def,
    multivariateGaussianPDFReal_def, likelihood_def]
  have hZinv : Z⁻¹ = ENNReal.ofReal Z.toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hz, ENNReal.ofReal_toReal hZ]
  rw [hZinv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [neg_add, ← neg_div, Real.exp_add]
  ring

/-- **The posterior density of a Gaussian prior and its modes.** For the prior `N(m, C)` with `C`
positive definite and a continuous potential `Φ(·; y)` bounded below by `M(ε) - ε ‖u‖²` for every
`ε > 0`, the posterior has Lebesgue density `k exp(-I(u))` with `k > 0` and
`I(u) = ½ ⟪u - m, C⁻¹ (u - m)⟫ + Φ(u; y)`, and its modes are exactly the minimizers of `I`. -/
theorem bayesPosterior_isMode_iff (C : Matrix ι ι ℝ) (hC : C.PosDef) (m : EuclideanSpace ℝ ι)
    (Φ : EuclideanSpace ℝ ι → Y → ℝ) (y : Y) (hΦ : Continuous fun u ↦ Φ u y)
    (hlow : ∀ ε > 0, ∃ M, ∀ u, M - ε * ‖u‖ ^ 2 ≤ Φ u y) :
    (∃ k : ℝ, 0 < k ∧ bayesPosterior (multivariateGaussian m C) Φ y =
      volume.withDensity (fun u ↦ ENNReal.ofReal
        (k * Real.exp (-(⟪u - m, (C⁻¹).toEuclideanLin (u - m)⟫ / 2 + Φ u y))))) ∧
      ∀ u, (bayesPosterior (multivariateGaussian m C) Φ y).IsMode u ↔
        ∀ v, ⟪u - m, (C⁻¹).toEuclideanLin (u - m)⟫ / 2 + Φ u y ≤
          ⟪v - m, (C⁻¹).toEuclideanLin (v - m)⟫ / 2 + Φ v y := by
  obtain ⟨k, hk, heq⟩ :=
    bayesPosterior_multivariateGaussian_eq_withDensity C hC m Φ y hΦ.measurable hlow
  refine ⟨⟨k, hk, heq⟩, fun u ↦ ?_⟩
  have hL : Continuous (C⁻¹).toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  rw [heq, Measure.isMode_withDensity_iff (by fun_prop) fun x ↦ by positivity]
  refine forall_congr' fun v ↦ ?_
  rw [mul_le_mul_iff_right₀ hk, Real.exp_le_exp, neg_le_neg_iff]

end TauCeti
