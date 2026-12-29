/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs

/-!
# Balls in metric spaces

A closed ball of nonpositive radius has at most one point (`Metric.subsingleton_closedBall`), so a
closed ball containing two distinct points has positive radius
(`Metric.pos_of_mem_closedBall_of_ne`).
-/

public section

namespace Metric

/-- A closed ball containing two distinct points has positive radius. -/
theorem pos_of_mem_closedBall_of_ne {X : Type*} [MetricSpace X] {c x y : X} {r : ℝ}
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) (hxy : x ≠ y) : 0 < r :=
  lt_of_not_ge fun hr ↦ hxy (subsingleton_closedBall c hr hx hy)

/-- The center belongs to the ball with `x` added, even when `dist x y` is zero. -/
theorem mem_insert_ball_dist_self {X : Type*} [MetricSpace X] (x y : X) :
    y ∈ insert x (ball y (dist x y)) := by
  rcases eq_or_ne x y with h | h
  exacts [Or.inl h.symm, Or.inr (mem_ball_self (dist_pos.mpr h))]

end Metric
