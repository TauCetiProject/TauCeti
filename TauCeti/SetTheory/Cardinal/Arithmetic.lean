/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Cardinal arithmetic

Elementary bounds on the cardinalities of unions, complementing Mathlib's
`Mathlib.SetTheory.Cardinal.Arithmetic`.

## Main results

* `Set.Finite.mk_biUnion_lt`: a finite union of sets of cardinality less than an infinite cardinal
  `c` has cardinality less than `c`.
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

end
