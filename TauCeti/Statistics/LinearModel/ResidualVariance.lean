/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SecondOrder

/-!
# The residual variance of a linear model

Let `Y = μ + ε` with `ε` white noise of variance `σ²` in a finite-dimensional real inner product
space `F` of dimension `n`, and let `L` be a subspace of dimension `p`. The residual sum of squares
`‖Y - P_L Y‖²` has mean `‖μ - P_L μ‖² + σ² (n - p)`, which is `σ² (n - p)` when the mean `μ` lies
in `L`. For `μ ∈ L`, the fitted value `P_L Y` has mean squared error `σ² p`, and, when `n > p`,
the residual sum of squares divided by `n - p` is an unbiased estimator of `σ²`. These follow from
`TauCeti.IsCenteredWithCovariance.integral_norm_starProjection_add_sq`.

## Main results

* `TauCeti.IsCenteredWithCovariance.integral_norm_sub_starProjection_sq`: the residual sum of
  squares has mean `‖μ - P_L μ‖² + σ² (n - p)`.
* `TauCeti.IsCenteredWithCovariance.integral_norm_starProjection_sub_sq`: the fitted value has
  mean squared error `σ² p`.
* `TauCeti.IsCenteredWithCovariance.integral_norm_sub_starProjection_sq_div`: the unbiased
  estimator of `σ²`.

## References

* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, §16.1 for the
  residual variance.
-/

public section

open MeasureTheory Module

namespace TauCeti.IsCenteredWithCovariance

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → F} {σ : ℝ}

/-- **The residual sum of squares.** For white noise `ε` of variance `σ²`, a subspace `L` and a
mean `μ`, the residual sum of squares `‖Y - P_L Y‖²` of `Y = μ + ε` has mean
`‖μ - P_L μ‖² + σ² (n - p)`, where `n = dim F` and `p = dim L`. -/
theorem integral_norm_sub_starProjection_sq
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) (L : Submodule ℝ F) (μ : F) :
    ∫ ω, ‖μ + ε ω - L.starProjection (μ + ε ω)‖ ^ 2 ∂P =
      ‖μ - L.starProjection μ‖ ^ 2 + σ ^ 2 * (finrank ℝ F - finrank ℝ L) := by
  have h' := h.integral_norm_starProjection_add_sq Lᗮ μ
  simp only [Submodule.starProjection_orthogonal_val] at h'
  rw [h', ← L.finrank_add_finrank_orthogonal]
  push_cast
  ring

/-- **The fitted value.** For white noise `ε` of variance `σ²` and a mean `μ` in a subspace `L`,
the fitted value `P_L Y` of `Y = μ + ε` has mean squared error `σ² p`, where `p = dim L`. -/
theorem integral_norm_starProjection_sub_sq
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) {L : Submodule ℝ F} {μ : F}
    (hμ : μ ∈ L) :
    ∫ ω, ‖L.starProjection (μ + ε ω) - μ‖ ^ 2 ∂P = σ ^ 2 * finrank ℝ L := by
  have h' := h.integral_norm_starProjection_add_sq L 0
  simp only [zero_add, map_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h'
  rw [← h']
  congr 1 with ω
  rw [map_add, L.starProjection_eq_self_iff.2 hμ, add_sub_cancel_left]

/-- **The unbiased estimator of the variance.** For white noise `ε` of variance `σ²`, a mean `μ`
in a subspace `L` of dimension `p` and `n = dim F > p`, the residual sum of squares divided by
`n - p` is an unbiased estimator of `σ²`. -/
theorem integral_norm_sub_starProjection_sq_div
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) {L : Submodule ℝ F} {μ : F}
    (hμ : μ ∈ L) (hL : finrank ℝ L < finrank ℝ F) :
    ∫ ω, ‖μ + ε ω - L.starProjection (μ + ε ω)‖ ^ 2 / (finrank ℝ F - finrank ℝ L) ∂P = σ ^ 2 := by
  have hpos : (0 : ℝ) < finrank ℝ F - finrank ℝ L := sub_pos.2 (by exact_mod_cast hL)
  rw [integral_div, h.integral_norm_sub_starProjection_sq L μ, L.starProjection_eq_self_iff.2 hμ,
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add, mul_div_assoc, div_self hpos.ne', mul_one]

end TauCeti.IsCenteredWithCovariance
