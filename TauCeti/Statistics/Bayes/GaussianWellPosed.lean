/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import TauCeti.Statistics.Bayes.LinearGaussianMAP
public import TauCeti.Statistics.Bayes.Stability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Well-posedness for finite data with Gaussian noise

For finite data `y = G u + η` with Gaussian noise `η ~ N(0, Γ)`, the potential is the Gaussian
potential `Φ(u; y) = ½ ⟪y - G u, Γ⁻¹ (y - G u)⟫`. If the observation map `G` grows at most like
`exp(ε ‖u‖² + M(ε))` for every `ε > 0` and is Lipschitz on bounded sets, then the potential is
nonnegative (a lower bound with `M = 0`), bounded on bounded sets, Lipschitz in `u` on bounded
sets, and Lipschitz in the data with constant `exp(ε ‖u‖² + C(ε, r))`. With a Gaussian prior,
Fernique's theorem supplies the Gaussian tail `∫ exp(α ‖u‖²) dμ₀ < ∞`, so the posterior is a
probability measure for every datum and depends locally Lipschitz continuously on the data in the
Hellinger distance.

The bounds rest on the identity `⟪a, T a⟫ - ⟪b, T b⟫ = ⟪a - b, T a⟫ + ⟪b, T (a - b)⟫` for the
linear map `T` of `Γ⁻¹` on the data space; nothing about `Γ` beyond positive semidefiniteness,
which makes the potential nonnegative, is used.

## Main results

* `TauCeti.gaussianPotential_assumptions`: the lower bound, the bound on bounded sets, the
  Lipschitz bound in `u` and the Lipschitz bound in the data for the Gaussian potential.
* `TauCeti.bayesPosterior_gaussian_wellPosed`: for a Gaussian prior on a separable Banach space,
  every posterior is a probability measure, and the posterior depends locally Lipschitz
  continuously on the data in the squared Hellinger distance.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Assumption 2.7 and Lemma 2.8, pp. 471–472, and Corollary 4.4, p. 503.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The difference of the quadratic forms of a bounded linear map `T` at `a` and at `b`:
`|⟪a, T a⟫ - ⟪b, T b⟫| ≤ c ‖a - b‖ (‖a‖ + ‖b‖)` when `‖T v‖ ≤ c ‖v‖`. -/
private theorem abs_inner_sub_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} {c : ℝ} (hT : ∀ v, ‖T v‖ ≤ c * ‖v‖) (a b : E) :
    |⟪a, T a⟫ - ⟪b, T b⟫| ≤ c * ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have h : ⟪a, T a⟫ - ⟪b, T b⟫ = ⟪a - b, T a⟫ + ⟪b, T (a - b)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  have h₁ := (abs_real_inner_le_norm (a - b) (T a)).trans
    (mul_le_mul_of_nonneg_left (hT a) (norm_nonneg _))
  have h₂ := (abs_real_inner_le_norm b (T (a - b))).trans
    (mul_le_mul_of_nonneg_left (hT (a - b)) (norm_nonneg _))
  linarith

/-- The Gaussian potential is half a bounded quadratic form of the residual `y - G u`: for some
`c ≥ 0`, `2 Φ(u; y) ≤ c ‖y - G u‖²` and
`2 |Φ(u₁; y₁) - Φ(u₂; y₂)| ≤ c ‖r₁ - r₂‖ (‖r₁‖ + ‖r₂‖)` for the residuals `rᵢ = yᵢ - G uᵢ`. -/
private theorem exists_gaussianPotential_bounds {X : Type*} (Γ : Matrix κ κ ℝ)
    (G : X → EuclideanSpace ℝ κ) :
    ∃ c, 0 ≤ c ∧ (∀ u y, 2 * gaussianPotential Γ G u y ≤ c * ‖y - G u‖ ^ 2) ∧
      ∀ u₁ u₂ y₁ y₂, 2 * |gaussianPotential Γ G u₁ y₁ - gaussianPotential Γ G u₂ y₂| ≤
        c * ‖y₁ - G u₁ - (y₂ - G u₂)‖ * (‖y₁ - G u₁‖ + ‖y₂ - G u₂‖) := by
  set T := (Γ⁻¹).toEuclideanLin
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 ≤ c ∧ ∀ v, ‖T v‖ ≤ c * ‖v‖ :=
    ⟨_, norm_nonneg _, fun v ↦ by simpa using (LinearMap.toContinuousLinearMap T).le_opNorm v⟩
  refine ⟨c, hc0, fun u y ↦ ?_, fun u₁ u₂ y₁ y₂ ↦ ?_⟩
  · have h := (le_abs_self _).trans ((abs_real_inner_le_norm (y - G u) (T (y - G u))).trans
      (mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)))
    rw [gaussianPotential_def]
    nlinarith
  · have h := abs_inner_sub_inner_le hc (y₁ - G u₁) (y₂ - G u₂)
    rw [gaussianPotential_def, gaussianPotential_def, ← sub_div, abs_div, abs_two]
    linarith

/-- **The conditions for the Gaussian potential** (Stuart, Lemma 2.8). If the observation map `G`
satisfies `‖G u‖ ≤ exp(ε ‖u‖² + M(ε))` for every `ε > 0` and is Lipschitz on bounded sets, then
the Gaussian potential of a positive semidefinite noise covariance `Γ` satisfies the lower bound
`Φ(u; y) ≥ M - ε ‖u‖²` (with `M = 0`), is bounded on bounded sets, is Lipschitz in `u` on bounded
sets, and is Lipschitz in the data `y` with constant `exp(ε ‖u‖² + C)` for data in a ball. -/
theorem gaussianPotential_assumptions {X : Type*} [SeminormedAddCommGroup X]
    (Γ : Matrix κ κ ℝ) (hΓ : Γ.PosSemidef) (G : X → EuclideanSpace ℝ κ)
    (hG₁ : ∀ ε > 0, ∃ M, ∀ u, ‖G u‖ ≤ Real.exp (ε * ‖u‖ ^ 2 + M))
    (hG₂ : ∀ r > 0, ∃ K, ∀ u₁ u₂, ‖u₁‖ < r → ‖u₂‖ < r → ‖G u₁ - G u₂‖ ≤ K * ‖u₁ - u₂‖) :
    (∀ ε > 0, ∀ r > 0, ∃ M, ∀ u y, ‖y‖ < r → M - ε * ‖u‖ ^ 2 ≤ gaussianPotential Γ G u y) ∧
      (∀ r > 0, ∃ K, ∀ u y, ‖u‖ < r → ‖y‖ < r → gaussianPotential Γ G u y ≤ K) ∧
      (∀ r > 0, ∃ L, ∀ u₁ u₂ y, ‖u₁‖ < r → ‖u₂‖ < r → ‖y‖ < r →
        |gaussianPotential Γ G u₁ y - gaussianPotential Γ G u₂ y| ≤ L * ‖u₁ - u₂‖) ∧
      ∀ ε > 0, ∀ r > 0, ∃ C, ∀ u y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
        |gaussianPotential Γ G u y₁ - gaussianPotential Γ G u y₂| ≤
          Real.exp (ε * ‖u‖ ^ 2 + C) * ‖y₁ - y₂‖ := by
  obtain ⟨c, hc0, hle, hq⟩ := exists_gaussianPotential_bounds Γ G
  -- On a ball of radius `r`, `‖G u‖ ≤ B r` with `B r = exp(r² + M(1))`.
  obtain ⟨M₁, hM₁⟩ := hG₁ 1 one_pos
  have hB (r : ℝ) (u : X) (hu : ‖u‖ < r) : ‖G u‖ ≤ Real.exp (r ^ 2 + M₁) := by
    refine (hM₁ u).trans (Real.exp_le_exp.2 ?_)
    nlinarith [norm_nonneg u]
  refine ⟨fun ε _ r _ ↦ ⟨0, fun u y _ ↦ ?_⟩, fun r _ ↦ ?_, fun r hr ↦ ?_, fun ε hε r hr ↦ ?_⟩
  · have := gaussianPotential_nonneg G u y hΓ
    nlinarith [norm_nonneg u]
  · refine ⟨c * (r + Real.exp (r ^ 2 + M₁)) ^ 2 / 2, fun u y hu hy ↦ ?_⟩
    have ha : ‖y - G u‖ ≤ r + Real.exp (r ^ 2 + M₁) :=
      (norm_sub_le _ _).trans (add_le_add hy.le (hB r u hu))
    have h₂ := mul_le_mul ha ha (norm_nonneg _) ((norm_nonneg _).trans ha)
    nlinarith [mul_le_mul_of_nonneg_left h₂ hc0, hle u y]
  · obtain ⟨K, hK⟩ := hG₂ r hr
    refine ⟨c * K * (r + Real.exp (r ^ 2 + M₁)), fun u₁ u₂ y hu₁ hu₂ hy ↦ ?_⟩
    have h := hq u₁ u₂ y y
    rw [show y - G u₁ - (y - G u₂) = -(G u₁ - G u₂) by abel, norm_neg] at h
    have ha := (norm_sub_le y (G u₁)).trans (add_le_add hy.le (hB r u₁ hu₁))
    have hb := (norm_sub_le y (G u₂)).trans (add_le_add hy.le (hB r u₂ hu₂))
    have hK' := hK u₁ u₂ hu₁ hu₂
    have h₃ : c * ‖G u₁ - G u₂‖ * (‖y - G u₁‖ + ‖y - G u₂‖) ≤
        c * (K * ‖u₁ - u₂‖) * (2 * (r + Real.exp (r ^ 2 + M₁))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK' hc0) (by linarith) (by positivity)
        (mul_nonneg hc0 ((norm_nonneg _).trans hK'))
    linarith
  · obtain ⟨M, hM⟩ := hG₁ ε hε
    refine ⟨Real.log (c * (r + Real.exp M) + 1), fun u y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    set E := Real.exp (ε * ‖u‖ ^ 2)
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    have hGu : ‖G u‖ ≤ E * Real.exp M := by
      rw [← Real.exp_add]
      exact hM u
    have hexp : Real.exp (ε * ‖u‖ ^ 2 + Real.log (c * (r + Real.exp M) + 1)) =
        E * (c * (r + Real.exp M) + 1) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
    have h := hq u u y₁ y₂
    rw [sub_sub_sub_cancel_right] at h
    have ha := (norm_sub_le y₁ (G u)).trans (add_le_add hy₁.le hGu)
    have hb := (norm_sub_le y₂ (G u)).trans (add_le_add hy₂.le hGu)
    have key : c * (‖y₁ - G u‖ + ‖y₂ - G u‖) ≤ 2 * (E * (c * (r + Real.exp M) + 1)) := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hE) hc0) hr.le,
        mul_le_mul_of_nonneg_left (add_le_add ha hb) hc0]
    rw [hexp]
    nlinarith [mul_le_mul_of_nonneg_left key (norm_nonneg (y₁ - y₂))]

/-- **Well-posedness for a Gaussian prior and finite data** (Stuart, Corollary 4.4). For a
Gaussian prior on a separable Banach space, Gaussian noise with a positive semidefinite covariance
`Γ` and an observation map `G` as in `TauCeti.gaussianPotential_assumptions`, the posterior is a
probability measure for every datum `y` and depends locally Lipschitz continuously on `y` in the
squared Hellinger distance. -/
theorem bayesPosterior_gaussian_wellPosed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ₀ : Measure X) [IsGaussian μ₀] (Γ : Matrix κ κ ℝ) (hΓ : Γ.PosSemidef)
    (G : X → EuclideanSpace ℝ κ)
    (hG₁ : ∀ ε > 0, ∃ M, ∀ u, ‖G u‖ ≤ Real.exp (ε * ‖u‖ ^ 2 + M))
    (hG₂ : ∀ r > 0, ∃ K, ∀ u₁ u₂, ‖u₁‖ < r → ‖u₂‖ < r → ‖G u₁ - G u₂‖ ≤ K * ‖u₁ - u₂‖) :
    (∀ y, IsProbabilityMeasure (bayesPosterior μ₀ (gaussianPotential Γ G) y)) ∧
      ∀ r > 0, ∃ C, ∀ y y', ‖y‖ < r → ‖y'‖ < r →
        sqHellinger (bayesPosterior μ₀ (gaussianPotential Γ G) y)
          (bayesPosterior μ₀ (gaussianPotential Γ G) y') ≤ C * ‖y - y'‖ ^ 2 := by
  obtain ⟨hlow, -, hlipu, hlip⟩ := gaussianPotential_assumptions Γ hΓ G hG₁ hG₂
  -- Fernique's theorem gives the Gaussian tail of the prior.
  obtain ⟨α, hα, hint⟩ := IsGaussian.exists_integrable_exp_sq μ₀
  have hμ₀ : ∃ α > 0, ∫⁻ u, ENNReal.ofReal (Real.exp (α * ‖u‖ ^ 2)) ∂μ₀ ≠ ⊤ :=
    ⟨α, hα, ((hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun u ↦ (Real.exp_pos _).le)).1 hint.2).ne⟩
  -- The potential is continuous in `u`, being Lipschitz on balls.
  have hm (y : EuclideanSpace ℝ κ) : Measurable fun u ↦ gaussianPotential Γ G u y := by
    refine Continuous.measurable (continuous_iff_continuousAt.2 fun u ↦ ?_)
    set R := max (‖u‖ + 1) (‖y‖ + 1)
    obtain ⟨L, hL⟩ := hlipu R (by positivity)
    have hLip : LipschitzOnWith (Real.toNNReal L) (fun u ↦ gaussianPotential Γ G u y)
        (Metric.ball 0 R) :=
      LipschitzOnWith.of_dist_le' fun u₁ hu₁ u₂ hu₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm]
        exact hL u₁ u₂ y (mem_ball_zero_iff.1 hu₁) (mem_ball_zero_iff.1 hu₂)
          (by linarith [le_max_right (‖u‖ + 1) (‖y‖ + 1)])
    exact hLip.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (by linarith [le_max_left (‖u‖ + 1) (‖y‖ + 1)])))
  refine ⟨fun y ↦ ?_, fun r _ ↦ sqHellinger_bayesPosterior_le μ₀ hμ₀ _ hm hlow hlip r⟩
  refine (bayesPosterior_isProbabilityMeasure μ₀ hμ₀ _ y (hm y) fun ε hε ↦ ?_).2.2
  obtain ⟨M, hM⟩ := hlow ε hε (‖y‖ + 1) (by positivity)
  exact ⟨M, fun u ↦ hM u y (by linarith)⟩

end TauCeti
