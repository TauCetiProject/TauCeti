/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Cardinal arithmetic

Elementary bounds on the cardinalities of unions and initial segments, complementing Mathlib's
`Mathlib.SetTheory.Cardinal.Arithmetic`.

## Main results

* `Set.Finite.mk_biUnion_lt`: a finite union of sets of cardinality less than an infinite cardinal
  `c` has cardinality less than `c`.
* `Cardinal.mk_Iic_le_max_aleph0_mk_Iio`: a closed initial segment `Iic a` has at most
  `max ℵ₀ #(Iio a)` elements.
-/

public section

universe u v

open Cardinal Set

/-- **A finite union of small sets is small.** If `c` is infinite, a union of finitely many sets of
cardinality less than `c` has cardinality less than `c`. -/
theorem Set.Finite.mk_biUnion_lt {α : Type u} {β : Type v} {s : Set β} (hs : s.Finite)
    {t : β → Set α} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (h : ∀ b ∈ s, #(t b) < c) :
    #(⋃ b ∈ s, t b : Set α) < c := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using aleph0_pos.trans_le hc
  | @insert b s _ _ ih =>
    rw [biUnion_insert]
    exact (mk_union_le _ _).trans_lt <| add_lt_of_lt hc (h b (mem_insert b s))
      (ih fun b' hb' ↦ h b' (mem_insert_of_mem b hb'))

/-- A closed initial segment has at most one element more than the open one, so it has at most
`max ℵ₀ #(Iio a)` elements. -/
theorem Cardinal.mk_Iic_le_max_aleph0_mk_Iio {α : Type u} [PartialOrder α] (a : α) :
    #(Iic a) ≤ max ℵ₀ #(Iio a) := by
  rw [← insert_Iio]
  refine mk_insert_le.trans ((add_le_max _ _).trans_eq ?_)
  rw [max_assoc, max_eq_right one_le_aleph0, max_comm]

/-- Through an injection into the initial ordinal of `κ`, every element of `N` has fewer than
`κ` predecessors. -/
theorem Cardinal.mk_preimage_Iio_ord_lt {κ : Cardinal.{u}} {N : Type u} (e : N ↪ κ.ord.ToType) (n : N) :
    #{m | e m < e n} < κ :=
  calc #{m | e m < e n} ≤ #(Set.Iio (e n)) :=
        Cardinal.mk_preimage_of_injective e (Set.Iio (e n)) e.injective
    _ < #κ.ord.ToType := Cardinal.mk_Iio_lt _ (by simp)
    _ = κ := Cardinal.mk_ord_toType κ

end
