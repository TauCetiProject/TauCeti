/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Sets.Closeds

/-!
# Translates of closed sets

The translate `F + x` of a closed subset `F` of a topological additive group is the preimage of `F`
under `y ↦ y - x`. This file relates it to the homeomorphism `y ↦ y + x`.

## Main results

* `TopologicalSpace.Closeds.preimage_sub_right_eq_preimage_addRight_symm`: the translate `F + x`
  of a closed set as a preimage under the inverse of the homeomorphism `y ↦ y + x`.
-/

public section

namespace TopologicalSpace.Closeds

variable {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The translate `F + x` of a closed set, the preimage of `F` under `y ↦ y - x`, is its preimage
under the inverse of the homeomorphism `y ↦ y + x`. -/
theorem preimage_sub_right_eq_preimage_addRight_symm (F : Closeds E) (x : E) :
    F.preimage (continuous_sub_right x) = F.preimage (Homeomorph.addRight x).symm.continuous := by
  ext y
  simp [sub_eq_add_neg, Homeomorph.addRight_symm]

end TopologicalSpace.Closeds
