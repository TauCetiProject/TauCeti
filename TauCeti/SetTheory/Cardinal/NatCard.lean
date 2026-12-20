/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Proper subtypes of small types

A proper subtype of a type with at most two elements has at most one element.
The bound uses extended cardinality, so no finiteness hypothesis is required.
-/

public section

namespace ENat

/-- Excluding one element from a type of cardinality at most two leaves at most one choice. -/
theorem subsingleton_subtype_of_card_le_two {α : Type*} {P : α → Prop}
    (h : card α ≤ 2) (a : α) (ha : ¬ P a) : Subsingleton {b // P b} := by
  have : Finite α := card_lt_top.mp (h.trans_lt (natCast_lt_top 2))
  rw [card_eq_coe_natCard] at h
  have hcard : Nat.card α ≤ 2 := natCast_le_natCast.mp h
  exact Finite.card_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ
    ((Finite.card_subtype_lt ha).trans_le hcard))

end ENat
