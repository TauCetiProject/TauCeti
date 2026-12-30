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
* `ZFSet.finite_coe_iff_card_lt_aleph0`: a set is finite exactly when its cardinality is less
  than `ℵ₀`.
* `ZFSet.insert_self_injective`: the successor operation `x ↦ insert x x` is injective.
* `ZFSet.induction_on_finite`: induction on finite sets.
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

/-- A set is finite exactly when its cardinality is less than `ℵ₀`. -/
theorem finite_coe_iff_card_lt_aleph0 {x : ZFSet.{u}} :
    (x : Set ZFSet.{u}).Finite ↔ card x < Cardinal.aleph0 := by
  rw [← Set.finite_coe_iff, ← Cardinal.mk_lt_aleph0_iff, SetLike.coe_sort_coe,
    cardinalMk_coe_sort, Cardinal.lift_lt_aleph0]

/-- The successor operation `x ↦ insert x x` on sets is injective. -/
theorem insert_self_injective : Function.Injective fun x : ZFSet.{u} ↦ insert x x := by
  intro n m (h : insert n n = insert m m)
  have hn : n ∈ insert m m := h ▸ mem_insert n n
  have hm : m ∈ insert n n := h ▸ mem_insert m m
  rcases mem_insert_iff.1 hn with hn | hn
  · exact hn
  rcases mem_insert_iff.1 hm with hm | hm
  · exact hm.symm
  exact (mem_asymm hn hm).elim

/-- **Induction on finite sets.** A property `p` holding of `∅` and preserved by inserting an
element not already present holds of every finite set. -/
@[elab_as_elim]
theorem induction_on_finite {p : ZFSet.{u} → Prop} {s : ZFSet.{u}}
    (hs : (s : Set ZFSet.{u}).Finite) (hempty : p ∅)
    (hinsert : ∀ ⦃a t : ZFSet.{u}⦄, a ∉ t → (t : Set ZFSet.{u}).Finite → p t → p (insert a t)) :
    p s := by
  suffices h : ∀ S : Set ZFSet.{u}, S.Finite → ∀ s : ZFSet.{u}, (s : Set ZFSet.{u}) = S → p s
    from h _ hs s rfl
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro s hs
    rw [← coe_empty, SetLike.coe_set_eq] at hs
    exact hs ▸ hempty
  | @insert a T ha hT ih =>
    intro s hs
    have has : a ∈ s := by simp [← SetLike.mem_coe, hs]
    have hdiff : ((s \ {a} : ZFSet.{u}) : Set ZFSet.{u}) = T := by
      rw [coe_sdiff, coe_singleton, hs, Set.insert_sdiff_self_of_notMem ha]
    have hseq : insert a (s \ {a}) = s := by
      rw [← SetLike.coe_set_eq, coe_insert, coe_sdiff, coe_singleton]
      exact Set.insert_sdiff_self_of_mem has
    exact hseq ▸ hinsert (by simp [← SetLike.mem_coe, hdiff, ha]) (hdiff ▸ hT) (ih _ hdiff)

end ZFSet
