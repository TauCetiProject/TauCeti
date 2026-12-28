/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.UnitInterval

/-!
# The closed and the open unit interval are contractible

The unit interval `[0, 1]` is a convex subset of `ℝ`, so it is contractible. So is the open interval
`(0, 1)`, here as a subset of the unit interval.
-/

public section

namespace unitInterval

/-- The unit interval is contractible, as a convex subset of `ℝ`. -/
instance contractibleSpace : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- The open unit interval, as a subset of the unit interval, is contractible. -/
instance contractibleSpace_Ioo : ContractibleSpace (Set.Ioo (0 : unitInterval) 1) := by
  have := (convex_Ioo (0 : ℝ) 1).contractibleSpace (Set.nonempty_Ioo.2 zero_lt_one)
  exact ((Topology.IsEmbedding.subtypeVal.homeomorphImage (Set.Ioo (0 : unitInterval) 1)).trans
    (.setCongr (by simp))).contractibleSpace (Y := Set.Ioo (0 : ℝ) 1)

end unitInterval
