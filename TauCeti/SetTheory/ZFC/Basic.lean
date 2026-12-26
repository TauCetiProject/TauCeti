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
* `ZFSet.mem_sUnion_sUnion_of_pair_mem_left`, `ZFSet.mem_sUnion_sUnion_of_pair_mem_right`: the
  entries of an ordered pair belonging to a set `r` belong to `⋃₀ ⋃₀ r`.
* `ZFSet.IsTransitive.mem_of_pair_mem_left`, `ZFSet.IsTransitive.mem_of_pair_mem_right`: the
  entries of an ordered pair belonging to a transitive set belong to it.
* `ZFSet.mk_func_out_mem`: each child of the chosen representative `x.out` of a ZFC set `x`
  represents an element of `x`.
* `ZFSet.finite_coe_prod`: the set of ordered pairs of elements of two finite sets is finite.
-/

public section

universe u

namespace ZFSet

/-- The singleton of the first entry of an ordered pair is an element of the pair. -/
theorem singleton_mem_pair (x y : ZFSet.{u}) : ({x} : ZFSet.{u}) ∈ pair x y := by
  rw [← SetLike.mem_coe, coe_pair]
  exact Or.inl rfl

@[simp]
theorem pair_ne_empty (x y : ZFSet.{u}) : pair x y ≠ ∅ :=
  fun h ↦ notMem_empty _ (h ▸ singleton_mem_pair x y)

@[simp]
theorem singleton_ne_empty (x : ZFSet.{u}) : ({x} : ZFSet.{u}) ≠ ∅ :=
  fun h ↦ notMem_empty _ (h ▸ mem_singleton.2 rfl)

theorem ne_singleton_self (x : ZFSet.{u}) : x ≠ {x} :=
  fun h ↦ mem_irrefl _ (h.symm ▸ mem_singleton.2 rfl)

/-- The unordered pair of the two entries of an ordered pair is an element of the pair. -/
theorem pair_mem_pair (x y : ZFSet.{u}) : ({x, y} : ZFSet.{u}) ∈ pair x y := by
  rw [← SetLike.mem_coe, coe_pair]
  exact Or.inr rfl

/-- The first entry of an ordered pair belonging to a set `r` belongs to `⋃₀ ⋃₀ r`. -/
theorem mem_sUnion_sUnion_of_pair_mem_left {x y r : ZFSet.{u}} (h : pair x y ∈ r) :
    x ∈ ⋃₀ ⋃₀ r :=
  mem_sUnion_of_mem (mem_singleton.2 rfl) (mem_sUnion_of_mem (singleton_mem_pair x y) h)

/-- The second entry of an ordered pair belonging to a set `r` belongs to `⋃₀ ⋃₀ r`. -/
theorem mem_sUnion_sUnion_of_pair_mem_right {x y r : ZFSet.{u}} (h : pair x y ∈ r) :
    y ∈ ⋃₀ ⋃₀ r :=
  mem_sUnion_of_mem (mem_pair.2 (.inr rfl)) (mem_sUnion_of_mem (pair_mem_pair x y) h)

/-- The first entry of an ordered pair belonging to a transitive set belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_left {M : ZFSet.{u}} (hM : M.IsTransitive)
    {x y : ZFSet.{u}} (h : pair x y ∈ M) : x ∈ M :=
  hM.mem_trans (mem_singleton.2 rfl) (hM.mem_trans (singleton_mem_pair x y) h)

/-- The second entry of an ordered pair belonging to a transitive set belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_right {M : ZFSet.{u}} (hM : M.IsTransitive)
    {x y : ZFSet.{u}} (h : pair x y ∈ M) : y ∈ M :=
  hM.mem_trans (mem_pair.2 (.inr rfl)) (hM.mem_trans (pair_mem_pair x y) h)

/-- The set represented by a child of the pre-set `x.out` is an element of `x`. -/
theorem mk_func_out_mem (x : ZFSet.{u}) (i : x.out.Type) : ZFSet.mk (x.out.Func i) ∈ x := by
  have h := mk_mem_iff.2 (PSet.func_mem x.out i)
  rwa [mk_out] at h

/-- The set of ordered pairs of elements of two finite sets is finite. -/
theorem finite_coe_prod {x y : ZFSet.{u}} (hx : (x : Set ZFSet.{u}).Finite)
    (hy : (y : Set ZFSet.{u}).Finite) :
    (prod x y : Set ZFSet.{u}).Finite :=
  ((hx.prod hy).image fun p ↦ pair p.1 p.2).subset fun z hz ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hz
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

end ZFSet
