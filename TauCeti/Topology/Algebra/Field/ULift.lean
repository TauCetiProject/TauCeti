/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Topology.Algebra.Field

/-!
# The universe lift of a topological division ring

The universe lift of a topological division ring is a topological division ring
(`ULift.isTopologicalDivisionRing`). Mathlib has the corresponding instance for topological rings.
-/

public section

/-- The universe lift of a topological division ring is a topological division ring. -/
instance ULift.isTopologicalDivisionRing {K : Type*} [DivisionRing K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] : IsTopologicalDivisionRing (ULift K) where
  continuousAt_inv₀ x hx := by
    have hx' : x.down ≠ 0 := fun h ↦ hx (ULift.down_injective h)
    exact continuous_uliftUp.continuousAt.comp <|
      (continuousAt_inv₀ hx').comp continuous_uliftDown.continuousAt
