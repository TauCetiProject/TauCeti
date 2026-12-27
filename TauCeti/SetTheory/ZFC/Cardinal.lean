/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.Cardinal

/-!
# Cardinality of unions and finiteness of ZFC sets

Facts about the cardinality `ZFSet.card x` of a ZFC set that complement Mathlib's
`ZFSet.lift_card_iUnion_le_sum_card`: for a regular cardinal `κ`, a union of fewer than `κ` sets
with fewer than `κ` members each has fewer than `κ` members, and a set has fewer than `ℵ₀` members
exactly when it is finite. Each statement does the bridging between `ZFSet.card` and the
cardinality of the underlying `Set ZFSet` once, so that its users do not repeat it.

## Main declarations

* `ZFSet.card_iUnion_lt_of_isRegular`: a union of fewer than a regular `κ` sets, each with fewer
  than `κ` members, has fewer than `κ` members.
* `ZFSet.card_lt_aleph0_iff_finite`: a set has fewer than `ℵ₀` members exactly when it is finite.
-/

public section

universe u v

open Cardinal

namespace ZFSet

variable {κ : Cardinal.{u}}

/-- For a regular cardinal `κ`, a union of fewer than `κ` sets, each with fewer than `κ` members,
has fewer than `κ` members. -/
theorem card_iUnion_lt_of_isRegular {ι : Type v} [Small.{u} ι] {f : ι → ZFSet.{u}}
    (hκ : κ.IsRegular) (hι : lift.{u} #ι < lift κ) (h : ∀ i, card (f i) < κ) :
    card (⋃ i, f i) < κ := by
  rw [← lift_lt.{u, v}]
  refine lift_card_iUnion_le_sum_card.trans_lt ?_
  rw [← lift_id'.{v, u} (sum _), lift_sum]
  exact sum_lt_lift_of_isRegular hκ.lift hι fun i ↦ lift_lt.2 (h i)

/-- A set has fewer than `ℵ₀` members exactly when it is finite. -/
theorem card_lt_aleph0_iff_finite {x : ZFSet.{u}} : card x < ℵ₀ ↔ (x : Set ZFSet.{u}).Finite := by
  rw [← lift_lt.{u, u + 1}, lift_aleph0, ← cardinalMk_coe_sort, ← SetLike.coe_sort_coe,
    mk_lt_aleph0_iff, Set.finite_coe_iff]

end ZFSet
