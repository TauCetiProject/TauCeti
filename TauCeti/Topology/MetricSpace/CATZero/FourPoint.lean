/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero
public import TauCeti.Topology.MetricSpace.RealTree.Basic

/-!
# Geodesic four-point spaces are CAT(0)

Along a segment in a space satisfying Gromov's four-point condition, the distance to a
fixed point is the maximum of the two lower bounds from the triangle inequality.
At the midpoint this gives the Bruhat–Tits inequality by squaring.
-/

public section

namespace TauCeti.FourPointCondition

variable {X : Type*} [PseudoMetricSpace X]

/-- A geodesic pseudometric space satisfying the four-point condition is CAT(0). -/
theorem isCATZeroSpace [IsGeodesicSpace X] (h : FourPointCondition X) : IsCATZeroSpace X where
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    have hm : m ∈ treeSegment x y := by rw [mem_treeSegment, hx, hy, add_halves]
    rw [h.dist_eq_max_of_mem_treeSegment hm z, hx, hy, max_sub_sub_right]
    rcases le_total (dist z x) (dist z y) with hxy | hyx
    · rw [max_eq_right hxy]
      have ht := abs_dist_sub_le z x y
      linarith only [sq_le_sq.mpr (ht.trans (le_abs_self _))]
    · rw [max_eq_left hyx]
      have ht := abs_dist_sub_le z y x
      rw [dist_comm y x] at ht
      linarith only [sq_le_sq.mpr (ht.trans (le_abs_self _))]

end TauCeti.FourPointCondition
