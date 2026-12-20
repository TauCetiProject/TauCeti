/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Quadratic separation penalty for uniformly continuous functions

Let `u` and `v` be uniformly continuous real-valued functions on a subset `s` of a pseudometric
space satisfying a uniform upper bound `u z - v w ≤ M` for all `z, w ∈ s`, and suppose `u ≤ v`
on `s ∩ t`. Adding the quadratic separation penalty `-dist z w ^ 2 / (2 * ε)` transfers that
ordering to all pairs `(z, w) ∈ s × s` with `z ∈ t ∨ w ∈ t`, up to any positive error `η`, once
the doubling scale `ε > 0` is sufficiently small.

## Main statements

* `UniformContinuousOn.exists_sub_dist_sq_div_lt`: the quadratic penalty transfer estimate.

## Provenance

Adapted and generalized from PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Analysis/Metric/QuadraticPenalty.lean`, Apache-2.0.
-/

public section

open Set

/-- A quadratic separation penalty transfers an ordering `u ≤ v` on `s ∩ t` between two
uniformly continuous functions on `s` satisfying a uniform upper bound `u z - v w ≤ M` for all
`z, w ∈ s` to all pairs `(z, w) ∈ s × s` with `z ∈ t ∨ w ∈ t`, up to any positive error `η`,
for all sufficiently small doubling scales `ε > 0`. -/
theorem UniformContinuousOn.exists_sub_dist_sq_div_lt {X : Type*} [PseudoMetricSpace X]
    {s t : Set X} {u v : X → ℝ} {M η : ℝ}
    (hu : UniformContinuousOn u s) (hv : UniformContinuousOn v s)
    (hbound : ∀ z ∈ s, ∀ w ∈ s, u z - v w ≤ M)
    (hle : ∀ x ∈ s ∩ t, u x ≤ v x) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ z ∈ s, ∀ w ∈ s, z ∈ t ∨ w ∈ t →
      u z - v w - dist z w ^ 2 / (2 * ε) < η := by
  obtain ⟨du, hdu, huclose⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  obtain ⟨dv, hdv, hvclose⟩ := Metric.uniformContinuousOn_iff.mp hv η hη
  have hd : 0 < min du dv := lt_min hdu hdv
  have : 0 < max M 1 := lt_max_of_lt_right one_pos
  refine ⟨min du dv ^ 2 / (2 * max M 1), by positivity, fun ε hε z hz w hw h0 ↦ ?_⟩
  have hε0 := hε.1
  have hpen : 0 ≤ dist z w ^ 2 / (2 * ε) := by positivity
  by_cases hclose : dist z w < min du dv
  · rcases h0 with hz0 | hw0
    · have hv' := hvclose z hz w hw (hclose.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at hv'
      linarith [(abs_lt.mp hv').2, hle z ⟨hz, hz0⟩]
    · have hu' := huclose z hz w hw (hclose.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at hu'
      linarith [(abs_lt.mp hu').2, hle w ⟨hw, hw0⟩]
  · have hsq : min du dv ^ 2 ≤ dist z w ^ 2 := pow_le_pow_left₀ hd.le (not_lt.mp hclose) 2
    have hsmall := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * max M 1)).mp hε.2
    have hlarge : max M 1 ≤ dist z w ^ 2 / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [hbound z hz w hw, le_max_left M 1]
