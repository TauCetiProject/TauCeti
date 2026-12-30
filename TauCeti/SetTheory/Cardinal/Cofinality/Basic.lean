/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Basic

/-!
# Cofinality of orders

Additions to Mathlib's `Mathlib.SetTheory.Cardinal.Cofinality.Basic`.

## Main declarations

* `TauCeti.bddAbove_range_of_card_lt_cof`: a function into a linear order whose domain has lifted
  cardinality strictly below the cofinality of the target has bounded range.
-/

public section

universe u v

open Cardinal

namespace TauCeti

/-- A function into a linear order whose domain has lifted cardinality strictly below the
cofinality of the target has bounded range. -/
theorem bddAbove_range_of_card_lt_cof {α : Type u} {ι : Type v} [LinearOrder ι]
    (f : α → ι) (hcard : Cardinal.lift.{v} #α < Cardinal.lift.{u} (Order.cof ι)) :
    BddAbove (Set.range f) := by
  refine .of_not_isCofinal fun hcof ↦ hcard.not_ge ?_
  exact (Cardinal.lift_le.2 (Order.cof_le hcof)).trans Cardinal.mk_range_le_lift

end TauCeti
