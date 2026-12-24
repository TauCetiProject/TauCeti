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
`(0, 1)`, here as the points of the unit interval other than its two ends.
-/

public section

namespace unitInterval

/-- The unit interval is contractible, as a convex subset of `ℝ`. -/
instance contractibleSpace : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- The open unit interval, as the points of the unit interval other than its ends, is
contractible. -/
instance contractibleSpace_ne_one_ne_zero :
    ContractibleSpace {t : unitInterval // t ≠ 1 ∧ t ≠ 0} := by
  have e : {t : unitInterval // t ≠ 1 ∧ t ≠ 0} ≃ₜ Set.Ioo (0 : ℝ) 1 :=
    { toFun t := ⟨t, unitInterval.pos_iff_ne_zero.2 t.property.2,
        unitInterval.lt_one_iff_ne_one.2 t.property.1⟩
      invFun t := ⟨⟨t, t.property.1.le, t.property.2.le⟩,
        unitInterval.lt_one_iff_ne_one.1 t.property.2,
        unitInterval.pos_iff_ne_zero.1 t.property.1⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := (convex_Ioo (0 : ℝ) 1).contractibleSpace (Set.nonempty_Ioo.2 zero_lt_one)
  exact e.contractibleSpace

end unitInterval
