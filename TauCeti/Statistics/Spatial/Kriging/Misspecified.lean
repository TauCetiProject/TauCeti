/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Simple

/-!
# Prediction under a misspecified second-order structure

Let the observations `Y` and the predictand `ψ` be centred and square integrable under a true law
`P₀` and a presumed law `P₁`, and let the second moments under the two laws be comparable on the
linear span of `ψ` and `Y`: `a E₀ h² ≤ E₁ h² ≤ b E₀ h²` with `a > 0`. Write `e₀` and `e₁` for the
errors of the best affine predictors computed under `P₀` and `P₁`. Assume `E₀ e₀² > 0`. Then

* `E₀ e₁² = E₀ e₀² + E₀ (e₁ − e₀)²` (Pythagoras: `e₁ − e₀` is a combination of the observations);
* `E₀ e₁² / E₀ e₀² ≤ 1 + (b − a)² / (4ab)` (Cleveland's bound on the loss of efficiency);
* `a ≤ E₁ e₁² / E₀ e₁² ≤ b` (the presumed mean squared error of the presumed predictor is
  comparable with its true one).

## Main results

* `TauCeti.misspecified_prediction_bounds`: the three statements for the prediction errors.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §3.2: (1), p. 58; (3)–(4), p. 59; Theorem 1, (5), p. 60, with its
  proof on pp. 60–61.

## Provenance

Adapted from `MSSS/Geostatistics/Equivalence.lean` in B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P₀ P₁ : Measure Ω}

variable {ι : Type*} [Fintype ι]

/-- **Pythagoras, Cleveland's bound and the presumed-error bounds.** Let the observations `Y` and
the predictand `ψ` be centred and square integrable under the true law `P₀` and the presumed law
`P₁`, and let `a ≤ E₁ h² / E₀ h² ≤ b` for every `h` in their linear span with `E₀ h² > 0`. With
`eⱼ` the error of the best affine predictor computed under `Pⱼ`, assume `a > 0` and
`E₀ e₀² > 0`. Then
`1 ≤ E₀ e₁² / E₀ e₀² = 1 + E₀ (e₁ − e₀)² / E₀ e₀² ≤ 1 + (b − a)² / (4ab)` and
`a ≤ E₁ e₁² / E₀ e₁² ≤ b`. -/
theorem misspecified_prediction_bounds [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} (hY₀ : ∀ i, MemLp (Y i) 2 P₀) (hY₁ : ∀ i, MemLp (Y i) 2 P₁)
    (hψ₀ : MemLp ψ 2 P₀) (hψ₁ : MemLp ψ 2 P₁) (hcY₀ : ∀ i, P₀[Y i] = 0)
    (hcY₁ : ∀ i, P₁[Y i] = 0) (hcψ₀ : P₀[ψ] = 0) (hcψ₁ : P₁[ψ] = 0) {a b : ℝ} (ha : 0 < a)
    (hcomp : ∀ (c₀ : ℝ) (c : ι → ℝ),
      0 < ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀ →
        a * ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀ ≤
            ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₁ ∧
          ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₁ ≤
            b * ∫ ω, (c₀ * ψ ω + ∑ i, c i * Y i ω) ^ 2 ∂P₀)
    (he : 0 < ∫ ω, predictionError P₀ Y ψ ω ^ 2 ∂P₀) :
    let e₀ := predictionError P₀ Y ψ
    let e₁ := predictionError P₁ Y ψ
    1 ≤ (∫ ω, e₁ ω ^ 2 ∂P₀) / ∫ ω, e₀ ω ^ 2 ∂P₀ ∧
      (∫ ω, e₁ ω ^ 2 ∂P₀) / (∫ ω, e₀ ω ^ 2 ∂P₀) =
        1 + (∫ ω, (e₁ ω - e₀ ω) ^ 2 ∂P₀) / ∫ ω, e₀ ω ^ 2 ∂P₀ ∧
      (∫ ω, e₁ ω ^ 2 ∂P₀) / (∫ ω, e₀ ω ^ 2 ∂P₀) ≤ 1 + (b - a) ^ 2 / (4 * a * b) ∧
      a ≤ (∫ ω, e₁ ω ^ 2 ∂P₁) / ∫ ω, e₁ ω ^ 2 ∂P₀ ∧
      (∫ ω, e₁ ω ^ 2 ∂P₁) / (∫ ω, e₁ ω ^ 2 ∂P₀) ≤ b := by
  dsimp only
  -- `e₁ = e₀ + d`, where `d` is the difference of the two predictors.
  let u : ι → ℝ := (bestAffineWeights P₀ Y ψ).2 - (bestAffineWeights P₁ Y ψ).2
  have he₀ := predictionError_apply_of_integral_eq_zero hY₀ hψ₀ hcY₀ hcψ₀
  have hrel (ω : Ω) :
      predictionError P₁ Y ψ ω = predictionError P₀ Y ψ ω + (0 + ∑ i, u i * Y i ω) := by
    simp only [u, he₀, predictionError_apply_of_integral_eq_zero hY₁ hψ₁ hcY₁ hcψ₁,
      Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hLp₀ := memLp_predictionError hY₀ hψ₀ P₀
  have hor₀ := integral_predictionError_mul hY₀ hψ₀ 0 u
  have hor₁ := integral_predictionError_mul hY₁ hψ₁ 0 u
  simp only [hrel] at hor₁
  have key := hLp₀.integral_add_sq_div_bounds (b := b) (memLp_predictionError hY₁ hψ₁ P₀)
    (memLp_const_add_sum_mul hY₀ 0 u) (memLp_const_add_sum_mul hY₁ 0 u) hor₀ hor₁ ha he fun t ↦ ?_
  · simpa only [hrel, add_sub_cancel_left] using key
  · have hspan (ω : Ω) : predictionError P₀ Y ψ ω + t * (0 + ∑ i, u i * Y i ω) =
        1 * ψ ω + ∑ i, (t * u i - (bestAffineWeights P₀ Y ψ).2 i) * Y i ω := by
      simp only [he₀, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    simp only [hspan]
    refine hcomp 1 _ ?_
    simp only [← hspan]
    rw [hLp₀.integral_add_const_mul_sq (memLp_const_add_sum_mul hY₀ 0 u), hor₀, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg he
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))

end TauCeti
