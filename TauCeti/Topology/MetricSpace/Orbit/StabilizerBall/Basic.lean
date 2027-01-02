/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Stabilizer-invariant metric balls

For an isometric action of `G` on a pseudometric space `X`, the stabilizer of a point
preserves the open ball about it, with the inherited action and metric. When the point is fixed
by every element, the open ball is invariant under the whole group.

The stabilizer-invariance argument is adapted from
[`mappingClass_stabilizer_mapsTo_ball`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliStabilizerBall.lean#L118)
in `shuxuezhuyi/lean-low-dimensional-topology`, released under the
[Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Metric Set

universe u v

/-- An invariant subset of an isometric action inherits the isometric action. -/
instance SubMulAction.instIsIsometricSMul {M X : Type*} [PseudoEMetricSpace X] [SMul M X]
    [IsIsometricSMul M X] (s : SubMulAction M X) : IsIsometricSMul M s :=
  ⟨fun g u v ↦ by
    simpa only [Subtype.edist_eq, SubMulAction.val_smul] using edist_smul_left g (u : X) (v : X)⟩

namespace MulAction

section FixedPoint

variable (G : Type u) {X : Type v} [SMul G X] [PseudoMetricSpace X] [IsIsometricSMul G X]

/-- The open ball about a point fixed by the action, as an invariant subset. -/
def ballOfFixedPoint (x : X) (r : ℝ) (hx : ∀ g : G, g • x = x) : SubMulAction G X where
  carrier := ball x r
  smul_mem' g y hy := by
    simpa only [hx g] using (isometry_smul X g).mapsTo_ball x r hy

/-- The underlying set of the invariant ball is the open metric ball. -/
@[simp]
theorem coe_ballOfFixedPoint (x : X) (r : ℝ) (hx : ∀ g : G, g • x = x) :
    (ballOfFixedPoint G x r hx : Set X) = ball x r := by rfl

/-- Membership in the invariant ball is given by distance to the fixed point. -/
@[simp]
theorem mem_ballOfFixedPoint (x : X) (r : ℝ) (hx : ∀ g : G, g • x = x) {y : X} :
    y ∈ ballOfFixedPoint G x r hx ↔ dist y x < r :=
  Iff.rfl

end FixedPoint

variable (G : Type u) {X : Type v} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [IsIsometricSMul G X]

/-- The open ball about `x`, invariant under the stabilizer of `x`. -/
def stabilizerBall (x : X) (r : ℝ) : SubMulAction (stabilizer G x) X :=
  ballOfFixedPoint (stabilizer G x) x r fun g ↦ by
    rw [Subgroup.smul_def]
    exact mem_stabilizer_iff.mp g.property

/-- The underlying set of the stabilizer-invariant ball is the open metric ball. -/
@[simp]
theorem coe_stabilizerBall (x : X) (r : ℝ) :
    (stabilizerBall G x r : Set X) = ball x r := by
  rw [stabilizerBall, coe_ballOfFixedPoint]

/-- A point belongs to the stabilizer-invariant ball exactly when its distance to the center
is less than the radius. -/
@[simp]
theorem mem_stabilizerBall (x : X) (r : ℝ) {y : X} :
    y ∈ stabilizerBall G x r ↔ dist y x < r := by
  rw [stabilizerBall, mem_ballOfFixedPoint]

end MulAction
