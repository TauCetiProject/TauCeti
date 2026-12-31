/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.Hyperbolic.Basic

/-!
# Euclidean spaces of dimension at least two are not Gromov hyperbolic

In a rectangle with sides `a` and `b` the two diagonals have total length `2√(a² + b²)`, while the
two sums of opposite sides are `2a` and `2b`. Under rescaling the difference between the first
number and the maximum of the other two grows without bound, so the four-point inequality fails for
every constant. Hence a real inner product space with two orthogonal vectors of nonzero norm is not
Gromov hyperbolic. In particular the Euclidean plane is not, in contrast with the real line, which
is `0`-hyperbolic by `Metric.isHyperbolicWith_real`.

## Main results

* `Metric.not_isGromovHyperbolic_of_inner_eq_zero`: a real inner product space containing two
  orthogonal vectors of nonzero norm is not Gromov hyperbolic.
* `Metric.not_isGromovHyperbolic_euclideanSpace_fin_two`: the Euclidean plane is not Gromov
  hyperbolic.
-/

public section

namespace Metric

/-- A real inner product space containing two orthogonal vectors `u` and `v` of nonzero norm is not
Gromov hyperbolic. -/
theorem not_isGromovHyperbolic_of_inner_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ ≠ 0) (hv : ‖v‖ ≠ 0) (huv : inner ℝ u v = 0) :
    ¬ IsGromovHyperbolic E := by
  rw [isGromovHyperbolic_iff]
  rintro ⟨δ, h⟩
  rw [isHyperbolicWith_iff_dist_add_dist_le] at h
  have hsq : ‖u + v‖ * ‖u + v‖ = ‖u‖ * ‖u‖ + ‖v‖ * ‖v‖ :=
    (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero u v).2 huv
  have hsub : ‖u - v‖ = ‖u + v‖ := norm_sub_eq_norm_add ((real_inner_comm u v).trans huv)
  have hu' : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' hu
  have hv' : 0 < ‖v‖ := (norm_nonneg v).lt_of_ne' hv
  have hlt : max ‖u‖ ‖v‖ < ‖u + v‖ := by
    refine max_lt ?_ ?_ <;> nlinarith [norm_nonneg (u + v)]
  obtain ⟨n, hn⟩ := Archimedean.arch (δ + 1) (sub_pos.2 hlt)
  -- In the rectangle with vertices `0, nu, nv, n(u + v)` the sum of the diagonals exceeds both sums
  -- of opposite sides by an amount proportional to `n`.
  have key := h 0 ((n : ℝ) • (u + v)) ((n : ℝ) • u) ((n : ℝ) • v)
  simp only [dist_eq_norm, zero_sub, norm_neg, ← smul_sub, add_sub_cancel_left,
    add_sub_cancel_right, norm_smul, hsub, Real.norm_natCast] at key
  rw [nsmul_eq_mul, mul_sub, mul_max_of_nonneg _ _ n.cast_nonneg] at hn
  grind

/-- The Euclidean plane is not Gromov hyperbolic. -/
theorem not_isGromovHyperbolic_euclideanSpace_fin_two :
    ¬ IsGromovHyperbolic (EuclideanSpace ℝ (Fin 2)) :=
  not_isGromovHyperbolic_of_inner_eq_zero (u := EuclideanSpace.single 0 1)
    (v := EuclideanSpace.single 1 1) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])

end Metric
