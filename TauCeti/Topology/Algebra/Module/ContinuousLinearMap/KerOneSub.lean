/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The nullspace of `1 - B`

For a continuous linear endomorphism `B` of a topological module, the nullspace of `1 - B` (of the
underlying linear map) consists of the fixed points of `B`.

## Main results

* `ContinuousLinearMap.mem_ker_one_sub_iff`: `y ∈ ker (1 - B)` exactly when `B y = y`.
-/

public section

namespace ContinuousLinearMap

/-- A vector lies in the nullspace of `1 - B` exactly when it is a fixed point of `B`. -/
theorem mem_ker_one_sub_iff {R N : Type*} [Ring R] [TopologicalSpace N] [AddCommGroup N]
    [IsTopologicalAddGroup N] [Module R N] {B : N →L[R] N} {y : N} :
    y ∈ LinearMap.ker ((1 - B : N →L[R] N) : N →ₗ[R] N) ↔ B y = y := by
  simp [sub_eq_zero, eq_comm (a := B y)]

end ContinuousLinearMap
