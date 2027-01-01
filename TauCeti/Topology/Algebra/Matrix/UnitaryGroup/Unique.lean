/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Unique

/-!
# Closed subgroups of `U(1)` are commutative

The unitary group `U(n)` over a commutative star ring is commutative when the index type `n` has a
single element, because `1 × 1` matrices commute. So every closed subgroup of `U(1)` is commutative.

## Main results

* `ClosedSubgroup.isMulCommutative_of_unique`: every closed subgroup of `U(1)` is commutative.
-/

public section

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜]

/-- On a singleton index type, every closed subgroup of `U(1)` is commutative. -/
instance isMulCommutative_of_unique [Unique n] (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    IsMulCommutative G :=
  isMulCommutative_iff.2 fun g h ↦ Subtype.ext <| Subtype.ext <|
    Matrix.uniqueStarRingEquiv.injective (by simp [Matrix.mul_apply, mul_comm])

end ClosedSubgroup
