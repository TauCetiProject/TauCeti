/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.Cardinal

/-!
# Cardinality of unions of ZFC sets

A bound on the cardinality `ZFSet.card x` of a union of ZFC sets that complements Mathlib's
`ZFSet.lift_card_iUnion_le_sum_card`: for a regular cardinal `κ`, a union of fewer than `κ` sets
with fewer than `κ` members each has fewer than `κ` members.

## Main declarations

* `ZFSet.card_range_le`: the range of a function on the elements of `x` has cardinality at most
  `card x`.
* `ZFSet.card_iUnion_lt_of_isRegular`: a union of fewer than a regular `κ` sets, each with fewer
  than `κ` members, has fewer than `κ` members.
-/

public section

universe u v

open Cardinal

namespace ZFSet

variable {κ : Cardinal.{u}}

/-- The range of a function on the elements of a ZFC set `x` has cardinality at most
`card x`. -/
theorem card_range_le {x : ZFSet.{u}} (f : x → ZFSet.{u}) : card (range f) ≤ card x := by
  rw [← lift_le.{u + 1}]
  exact (lift_card_range_le.{u + 1, u} (f := f)).trans_eq
    (by rw [cardinalMk_coe_sort, lift_lift])

/-- For a regular cardinal `κ`, a union of fewer than `κ` sets, each with fewer than `κ` members,
has fewer than `κ` members. -/
theorem card_iUnion_lt_of_isRegular {ι : Type v} [Small.{u} ι] {f : ι → ZFSet.{u}}
    (hκ : κ.IsRegular) (hι : lift.{u} #ι < lift κ) (h : ∀ i, card (f i) < κ) :
    card (⋃ i, f i) < κ := by
  rw [← lift_lt.{u, v}]
  refine lift_card_iUnion_le_sum_card.trans_lt ?_
  rw [← lift_id'.{v, u} (sum _), lift_sum]
  exact sum_lt_lift_of_isRegular hκ.lift hι fun i ↦ lift_lt.2 (h i)

end ZFSet
