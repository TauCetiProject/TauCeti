/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Basic

/-!
# Elements of ZFC sets

Membership facts about ZFC sets that complement Mathlib's `ZFSet.coe_pair` and
`PSet.func_mem`.

## Main declarations

* `ZFSet.singleton_mem_pair`, `ZFSet.pair_mem_pair`: the singleton `{x}` and the unordered pair
  `{x, y}` are elements of the Kuratowski pair `ZFSet.pair x y`.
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

/-- The set represented by a child of the pre-set `x.out` is an element of `x`. -/
theorem mk_func_out_mem (x : ZFSet.{u}) (i : x.out.Type) : ZFSet.mk (x.out.Func i) ∈ x := by
  have h := mk_mem_iff.2 (PSet.func_mem x.out i)
  rwa [mk_out] at h

end ZFSet
