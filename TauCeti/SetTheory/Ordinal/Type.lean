/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Well-orders with a last element

A well-order has a last element exactly when its order type is a successor ordinal. Mathlib states
this for the `<` of a well-founded linear order (`Ordinal.type_lt_mem_range_succ_iff`); here it is
stated for an arbitrary strict well-order `r`, for relations that do not come from an order
instance, such as the relation a configuration assigns to a binary relation symbol.

## Main results

* `Ordinal.type_mem_range_succ_iff`: the order type of a strict well-order `r` is a successor
  exactly when some element has no `r`-successor.
-/

public section

universe u

open Order Set

namespace Ordinal

variable {α : Type u} {r : α → α → Prop} [IsWellOrder α r]

/-- The order type of a strict well-order `r` is a successor ordinal exactly when `r` has a last
element, one that is not `r`-below any element. -/
theorem type_mem_range_succ_iff : type r ∈ range succ ↔ ∃ x, ∀ y, ¬ r x y := by
  -- Transport along an isomorphism with the canonical well-order of `type r`.
  obtain ⟨f⟩ := type_eq.1 (type_toType (type r)).symm
  rw [← type_toType (type r), type_lt_mem_range_succ_iff]
  simp_rw [isMax_iff_forall_not_lt]
  exact (f.toEquiv.exists_congr fun x => f.toEquiv.forall_congr fun y =>
    f.map_rel_iff.not.symm).symm

end Ordinal
