/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.UnitInterval

/-!
# The reflection of the unit interval is an isometry

Mathlib has the reflection `t ↦ 1 - t` of the unit interval as the function `unitInterval.symm` and
as the homeomorphism `unitInterval.symmHomeomorph`. It also preserves distances. The isometric
bijection `unitInterval.symmIsometryEquiv` exchanges the two endpoints, so it compares metric
structures on the interval that differ by the endpoint they distinguish.
-/

public section

namespace unitInterval

/-- The reflection `t ↦ 1 - t` of the unit interval preserves distances. -/
theorem isometry_symm : Isometry symm :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, coe_symm_eq, coe_symm_eq, Real.dist_eq, Real.dist_eq,
      sub_sub_sub_cancel_left, abs_sub_comm]

/-- The reflection `t ↦ 1 - t` of the unit interval as an isometric bijection. -/
def symmIsometryEquiv : unitInterval ≃ᵢ unitInterval where
  toEquiv := symmHomeomorph.toEquiv
  isometry_toFun := isometry_symm

@[simp]
theorem coe_symmIsometryEquiv : ⇑symmIsometryEquiv = symm := (rfl)

@[simp]
theorem symm_symmIsometryEquiv : symmIsometryEquiv.symm = symmIsometryEquiv := (rfl)

end unitInterval
