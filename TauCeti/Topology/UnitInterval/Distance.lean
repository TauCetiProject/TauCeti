/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Distances in the unit interval

The largest distance from `s` to a point of the unit interval, the radius of `[0, 1]` about `s`, is
the larger of `s` and `1 - s` (`unitInterval.iSup_edist`). It is `1` about each of the end points
(`unitInterval.iSup_edist_zero`, `unitInterval.iSup_edist_one`). The unit interval has diameter `1`
(`unitInterval.diam_univ`).
-/

public section

namespace unitInterval

/-- The largest distance from `s` to a point of the unit interval is the larger of `s` and `1 - s`,
its distances to the two end points. -/
theorem iSup_edist (s : I) : ⨆ t : I, edist s t = ENNReal.ofReal (max s (1 - s)) := by
  have hdist (t : I) : edist s t = ENNReal.ofReal |(s : ℝ) - t| := by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · rw [hdist, abs_sub_comm]
    refine ENNReal.ofReal_le_ofReal
      ((abs_sub_le_max_sub t.property.1 t.property.2 s).trans_eq ?_)
    rw [sub_zero, max_comm]
  · rw [ENNReal.ofReal_max]
    refine max_le (le_iSup_of_le 0 ?_) (le_iSup_of_le 1 ?_) <;> rw [hdist]
    · simp [abs_of_nonneg s.property.1]
    · rw [Set.Icc.coe_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 s.property.2)]

/-- The largest distance from `0` to a point of the unit interval is `1`, attained at `1`. -/
@[simp]
theorem iSup_edist_zero : ⨆ t : I, edist 0 t = 1 := by
  simp [iSup_edist]

/-- The largest distance from `1` to a point of the unit interval is `1`, attained at `0`. -/
@[simp]
theorem iSup_edist_one : ⨆ t : I, edist 1 t = 1 := by
  simp [iSup_edist]

/-- The unit interval has diameter `1`. -/
@[simp]
theorem diam_univ : Metric.diam (Set.univ : Set I) = 1 := by
  rw [← isometry_subtypeVal.diam_range, Subtype.range_coe, Real.diam_Icc zero_le_one, sub_zero]

end unitInterval
