/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.OnePoint
public import TauCeti.Topology.Compactification.OnePoint.SecondCountable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Second countability of functions vanishing at infinity

The supremum-norm topology on `C₀(X, Y)` is second countable when `X` is locally compact
and second countable and `Y` is a second-countable pseudometric space with a distinguished zero.
Extension by zero maps this space isometrically into the continuous maps on the compact
one-point compactification. In particular its scalar dual has sequential weak-* compact balls.
-/

public section

open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

/-- Functions vanishing at infinity on a second-countable locally compact Hausdorff space
have a second-countable supremum-norm topology. -/
instance instSecondCountableTopology {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [PseudoMetricSpace Y] [Zero Y]
    [SecondCountableTopology Y] : SecondCountableTopology C₀(X, Y) :=
  isometry_toOnePoint.isUniformInducing.isInducing.secondCountableTopology

end ZeroAtInftyContinuousMap
