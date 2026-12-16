/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Elements of ZFC sets

Membership facts about ZFC sets that complement Mathlib's `ZFSet.coe_pair`,
`ZFSet.IsTransitive.mem_trans` and `PSet.func_mem`.

## Main declarations

* `ZFSet.singleton_mem_pair`, `ZFSet.pair_mem_pair`: the singleton `{x}` and the unordered pair
  `{x, y}` are elements of the Kuratowski pair `ZFSet.pair x y`.
* `ZFSet.IsTransitive.mem_of_pair_mem_left`, `ZFSet.IsTransitive.mem_of_pair_mem_right`: the
  entries of an ordered pair belonging to a transitive set belong to it.
* `ZFSet.IsTransitive.empty_mem_of_mem`: a nonempty transitive set contains `∅`.
* `ZFSet.pair_mem_of_forall_insert_singleton_mem`: a set closed under unordered pairs is closed
  under Kuratowski pairs.
* `ZFSet.mk_func_out_mem`: each child of the chosen representative `x.out` of a ZFC set `x`
  represents an element of `x`.
-/

public section

universe u

namespace ZFSet

/-- The singleton of the first entry of an ordered pair is an element of the pair. -/
theorem singleton_mem_pair (x y : ZFSet.{u}) : ({x} : ZFSet.{u}) ∈ pair x y := by
  rw [← SetLike.mem_coe, coe_pair]
  exact Or.inl rfl

/-- The unordered pair of the two entries of an ordered pair is an element of the pair. -/
theorem pair_mem_pair (x y : ZFSet.{u}) : ({x, y} : ZFSet.{u}) ∈ pair x y := by
  rw [← SetLike.mem_coe, coe_pair]
  exact Or.inr rfl

/-- The first entry of an ordered pair belonging to a transitive set belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_left {M : ZFSet.{u}} (hM : M.IsTransitive)
    {x y : ZFSet.{u}} (h : pair x y ∈ M) : x ∈ M :=
  hM.mem_trans (mem_singleton.2 rfl) (hM.mem_trans (singleton_mem_pair x y) h)

/-- The second entry of an ordered pair belonging to a transitive set belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_right {M : ZFSet.{u}} (hM : M.IsTransitive)
    {x y : ZFSet.{u}} (h : pair x y ∈ M) : y ∈ M :=
  hM.mem_trans (mem_pair.2 (.inr rfl)) (hM.mem_trans (pair_mem_pair x y) h)

/-- A nonempty transitive set contains the empty set: an `∈`-descending search from one of its
elements stays in the set and ends at `∅`. -/
theorem IsTransitive.empty_mem_of_mem {M : ZFSet.{u}} (hM : M.IsTransitive) {x : ZFSet.{u}}
    (hx : x ∈ M) : ∅ ∈ M := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    obtain rfl | ⟨y, hy⟩ := x.eq_empty_or_nonempty
    exacts [hx, ih y hy (hM.mem_trans hy hx)]

/-- A set closed under unordered pairs contains the Kuratowski pair `{{x}, {x, y}}` of any two of
its elements. -/
theorem pair_mem_of_forall_insert_singleton_mem {M : ZFSet.{u}}
    (hpair : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : pair x y ∈ M :=
  hpair (pair_eq_singleton x ▸ hpair hx hx) (hpair hx hy)

/-- The set represented by a child of the pre-set `x.out` is an element of `x`. -/
theorem mk_func_out_mem (x : ZFSet.{u}) (i : x.out.Type) : ZFSet.mk (x.out.Func i) ∈ x := by
  have h := mk_mem_iff.2 (PSet.func_mem x.out i)
  rwa [mk_out] at h

end ZFSet
