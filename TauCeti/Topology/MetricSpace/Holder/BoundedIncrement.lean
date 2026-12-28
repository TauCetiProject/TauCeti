/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder bounds from increments with a term linear in the distance

A bounded function into a seminormed group whose increments between nearby points are bounded by a
Hölder term plus a term linear in the distance is Hölder: at small scales the linear term is
dominated by the Hölder term, and at large scales the bound on the values suffices. Such increment
bounds arise when a function is compared with a transported copy of itself, as for the parallel
transport of a section of a vector bundle, where the transport contributes the linear term.

## Main results

* `HolderOnWith.of_norm_le_of_norm_sub_le`: a function bounded by `B` whose increments at distance
  `d ≤ δ` are at most `C (κ d ^ α + d ‖f y‖)` is `α`-Hölder for `α ≤ 1`.
-/

public section

open scoped NNReal

/-- A function bounded by `B` whose increments at distance `d ≤ δ` are at most
`C (κ d ^ α + d ‖f y‖)` is `α`-Hölder for `α ≤ 1`: at small scales the bound on the increments
applies, and at large scales the bound on the values suffices. -/
theorem HolderOnWith.of_norm_le_of_norm_sub_le {X F : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup F] {α : ℝ≥0} (hα : α ≤ 1) {f : X → F} {s : Set X} {C κ B : ℝ≥0}
    {δ : ℝ} (hδ : 0 < δ) (hB : ∀ y ∈ s, ‖f y‖ ≤ B)
    (h : ∀ y ∈ s, ∀ z ∈ s, dist y z ≤ δ →
      ‖f y - f z‖ ≤ C * (κ * dist y z ^ (α : ℝ) + dist y z * ‖f y‖)) :
    HolderOnWith (C * (κ + B) + 2 * B * (min δ 1).toNNReal ^ (-(α : ℝ))) α f s := by
  have hr : ((min δ 1).toNNReal : ℝ) = min δ 1 := Real.coe_toNNReal _ (by positivity)
  refine HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.2 (lt_min hδ one_pos))
    (fun y hy z hz hyz ↦ ?_) fun y hy z hz ↦ ?_
  · rw [hr] at hyz
    have hpow := Real.self_le_rpow_of_le_one dist_nonneg (hyz.le.trans (min_le_right _ _))
      (NNReal.coe_le_one.2 hα)
    rw [dist_eq_norm]
    refine (h y hy z hz (hyz.le.trans (min_le_left _ _))).trans ?_
    push_cast
    rw [mul_assoc, add_mul, mul_comm (B : ℝ)]
    have := hB y hy
    gcongr
  · rw [dist_eq_norm]
    push_cast
    exact (norm_sub_le _ _).trans (by linarith [hB y hy, hB z hz])
