/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder bounds from increments with a term linear in the distance

A function whose values lie within a bounded distance of each other, and whose increments between
nearby points are bounded by a Hölder term plus a term linear in the distance, is Hölder: at small
scales the linear term is dominated by the Hölder term, and at large scales the bound on the
distances between values suffices. Such increment bounds arise when a function is compared with a
transported copy of itself, as for the parallel transport of a section of a vector bundle, where
the transport contributes the linear term.

## Main results

* `HolderOnWith.of_dist_le_add_mul_of_dist_le`: a function whose increments at distance `d ≤ δ`
  are at most `K d ^ α + L d` and whose values at points further apart lie within distance `D` of
  each other is `α`-Hölder for `α ≤ 1`.
-/

public section

open scoped NNReal

/-- A function whose increments at distance `d ≤ δ` are at most `K d ^ α + L d` and whose values at
points of `s` at distance at least `min δ 1` lie within distance `D` of each other is `α`-Hölder on
`s` for `α ≤ 1`, with constant `K + L + D (min δ 1) ^ (-α)`: at distances less than `min δ 1` the
linear term is dominated by the Hölder term, and at larger distances the bound `D` suffices. -/
theorem HolderOnWith.of_dist_le_add_mul_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {α : ℝ≥0} (hα : α ≤ 1) {f : X → Y} {s : Set X} {K L D : ℝ≥0}
    {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ →
      dist (f x) (f y) ≤ K * dist x y ^ (α : ℝ) + L * dist x y)
    (hD : ∀ x ∈ s, ∀ y ∈ s, min δ 1 ≤ dist x y → dist (f x) (f y) ≤ D) :
    HolderOnWith (K + L + D * (min δ 1).toNNReal ^ (-(α : ℝ))) α f s := by
  have hr : ((min δ 1).toNNReal : ℝ) = min δ 1 := Real.coe_toNNReal _ (by positivity)
  refine HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.2 (lt_min hδ one_pos))
    (fun x hx y hy hxy ↦ ?_) fun x hx y hy hxy ↦ hD x hx y hy (hr ▸ hxy)
  rw [hr] at hxy
  have hpow := Real.self_le_rpow_of_le_one dist_nonneg (hxy.le.trans (min_le_right _ _))
    (NNReal.coe_le_one.2 hα)
  refine (hf x hx y hy (hxy.le.trans (min_le_left _ _))).trans ?_
  push_cast
  rw [add_mul]
  gcongr
