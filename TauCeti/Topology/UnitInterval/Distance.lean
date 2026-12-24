/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import TauCeti.Topology.UnitInterval

/-!
# Distances in the unit interval

The largest distance from `0` to a point of the unit interval is `1`
(`unitInterval.iSup_edist_zero`): this is the radius of `[0, 1]` about its end point `0`.
-/

public section

namespace unitInterval

/-- The largest distance from `0` to a point of the unit interval is `1`, attained at `1`. -/
@[simp]
theorem iSup_edist_zero : ⨆ t : I, edist 0 t = 1 := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (le_iSup_of_le 1 ?_)
  · rw [edist_dist, ENNReal.ofReal_le_one, Subtype.dist_eq, Real.dist_eq]
    simpa using abs_coe_le_one t
  · rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    simp

end unitInterval
