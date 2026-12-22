/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Stabilizer-invariant metric balls

For an isometric action of `G` on a pseudometric space `X`, the stabilizer of a point
preserves the open ball about it, with the inherited action and metric.

The stabilizer-invariance argument is adapted from
[`mappingClass_stabilizer_mapsTo_ball`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliStabilizerBall.lean#L118)
in `shuxuezhuyi/lean-low-dimensional-topology`, released under the
[Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Metric Set

universe u v

namespace MulAction

variable (G : Type u) {X : Type v} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [IsIsometricSMul G X]

/-- The open ball about `x`, invariant under the stabilizer of `x`. -/
def stabilizerBall (x : X) (r : ℝ) : SubMulAction (stabilizer G x) X where
  carrier := ball x r
  smul_mem' g y hy := by
    have hfix : (g : G) • x = x := mem_stabilizer_iff.mp g.property
    simpa only [Subgroup.smul_def, hfix] using
      (isometry_smul X (g : G)).mapsTo_ball x r hy

/-- The underlying set of the stabilizer-invariant ball is the open metric ball. -/
@[simp]
theorem coe_stabilizerBall (x : X) (r : ℝ) :
    (stabilizerBall G x r : Set X) = ball x r := by rfl

/-- A point belongs to the stabilizer-invariant ball exactly when its distance to the center
is less than the radius. -/
@[simp]
theorem mem_stabilizerBall (x : X) (r : ℝ) {y : X} :
    y ∈ stabilizerBall G x r ↔ dist y x < r := Iff.rfl

/-- The stabilizer acts isometrically on the open ball about its fixed point. -/
instance stabilizerBall.instIsIsometricSMul (x : X) (r : ℝ) :
    IsIsometricSMul (stabilizer G x) (stabilizerBall G x r) :=
  ⟨fun g ↦ Isometry.of_dist_eq fun u v ↦ by
    simpa only [Subtype.dist_eq, SubMulAction.val_smul, Subgroup.smul_def] using
      dist_smul (g : G) (u : X) (v : X)⟩

end MulAction
