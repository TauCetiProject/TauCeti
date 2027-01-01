/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Universe lifts of proper spaces

The closed balls of `ULift X` are the preimages of the closed balls of `X` under the homeomorphism
`Homeomorph.ulift`, so `ULift X` is a proper space whenever `X` is.
-/

public section

/-- The universe lift of a proper space is proper. -/
instance ULift.properSpace {X : Type*} [PseudoMetricSpace X] [ProperSpace X] :
    ProperSpace (ULift X) where
  isCompact_closedBall x r :=
    Homeomorph.ulift.isCompact_preimage.mpr (isCompact_closedBall x.down r)
