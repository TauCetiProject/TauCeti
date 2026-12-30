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
* `ZFSet.forall_pair_mem_iff`: bounded universal quantification over Kuratowski ordered pairs in a
  set.
* `ZFSet.mk_func_out_mem`: each child of the chosen representative `x.out` of a ZFC set `x`
  represents an element of `x`.
* `ZFSet.finite_coe_prod`: the set of ordered pairs of elements of two finite sets is finite.
* `ZFSet.finite_coe_iff_card_lt_aleph0`: a set is finite exactly when its cardinality is less
  than `ℵ₀`.
* `ZFSet.countable_coe_iff_card_le_aleph0`: a set is countable exactly when its cardinality is at
  most `ℵ₀`.
* `ZFSet.insert_self_injective`: the successor operation `x ↦ insert x x` is injective.
* `ZFSet.not_isOrdinal_pair`: no Kuratowski ordered pair is a von Neumann ordinal.
* `ZFSet.IsFunc.eq_of_pair_mem`: a function relates each element of its domain to at most one
  value.
* `ZFSet.IsFunction`: predicate for function graphs without fixed domain and codomain, with
  `ZFSet.isFunction_iff`, `ZFSet.IsFunction.exists_pair_eq`, `ZFSet.IsFunction.eq_of_pair_mem`,
  `ZFSet.IsFunc.isFunction`, and `ZFSet.isFunction_iff_exists_isFunc`.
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

/-- Bounded universal quantification over Kuratowski ordered pairs in a set `f` is equivalent
to unbounded quantification over all ordered pairs belonging to `f`. -/
theorem forall_pair_mem_iff {f : ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop} :
    (∀ p ∈ f, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ b ∈ t, p = pair a b → P a b) ↔
      ∀ a b, pair a b ∈ f → P a b :=
  ⟨fun h a b hab ↦ h _ hab _ (singleton_mem_pair a b) a (mem_singleton.2 rfl)
      _ (pair_mem_pair a b) b (mem_pair.2 (.inr rfl)) rfl,
    fun h _ hp _ _ a _ _ _ b _ heq ↦ h a b (heq ▸ hp)⟩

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

/-- A set is countable exactly when its cardinality is at most `ℵ₀`. -/
theorem countable_coe_iff_card_le_aleph0 {x : ZFSet.{u}} :
    (x : Set ZFSet.{u}).Countable ↔ card x ≤ Cardinal.aleph0 := by
  rw [← Cardinal.le_aleph0_iff_set_countable, SetLike.coe_sort_coe,
    cardinalMk_coe_sort, Cardinal.lift_le_aleph0]

/-- No Kuratowski ordered pair is a von Neumann ordinal. -/
@[simp]
theorem not_isOrdinal_pair (a b : ZFSet.{u}) : ¬(pair a b).IsOrdinal := by
  intro h
  have h0 : ∅ ∈ pair a b :=
    ((isOrdinal_empty.subset_iff_eq_or_mem h).1 (empty_subset _)).resolve_left
      (pair_ne_empty a b).symm
  rcases mem_pair.1 h0 with h1 | h1
  · exact singleton_ne_empty a h1.symm
  · exact notMem_empty a (h1 ▸ mem_pair.2 (.inl rfl))

/-- The graph of a function relates each element of its domain to at most one element. -/
theorem IsFunc.eq_of_pair_mem {x y f : ZFSet.{u}} (hf : IsFunc x y f) {a b b' : ZFSet.{u}}
    (hb : pair a b ∈ f) (hb' : pair a b' ∈ f) : b = b' :=
  (hf.2 a (pair_mem_prod.1 (hf.1 hb)).1).unique hb hb'

/-- `IsFunction f` is the assertion that `f` is the graph of a function: every element of `f` is a
Kuratowski ordered pair, and no two pairs in `f` share the same first entry with distinct second
entries. -/
def IsFunction (f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ a b, p = pair a b) ∧ ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b'

/-- A function graph, restated. -/
theorem isFunction_iff {f : ZFSet.{u}} : IsFunction f ↔
    (∀ p ∈ f, ∃ a b, p = pair a b) ∧ ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b' :=
  Iff.rfl

/-- Every element of a function graph is a Kuratowski ordered pair. -/
theorem IsFunction.exists_pair_eq {f : ZFSet.{u}} (hf : IsFunction f) {p : ZFSet.{u}}
    (hp : p ∈ f) : ∃ a b, p = pair a b :=
  hf.1 p hp

/-- A function graph relates each element to at most one value. -/
theorem IsFunction.eq_of_pair_mem {f : ZFSet.{u}} (hf : IsFunction f) {a b b' : ZFSet.{u}}
    (hb : pair a b ∈ f) (hb' : pair a b' ∈ f) : b = b' :=
  hf.2 a b b' hb hb'

/-- A function from `x` to `y` is a function graph. -/
theorem IsFunc.isFunction {x y f : ZFSet.{u}} (hf : IsFunc x y f) : IsFunction f :=
  ⟨fun _ hp ↦ let ⟨a, _, b, _, h⟩ := mem_prod.1 (hf.1 hp); ⟨a, b, h⟩,
    fun _ _ _ hb hb' ↦ hf.eq_of_pair_mem hb hb'⟩

/-- A set is a function graph exactly when it is a function from some set to some set. -/
theorem isFunction_iff_exists_isFunc {f : ZFSet.{u}} : IsFunction f ↔ ∃ x y, IsFunc x y f := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, _, h⟩ ↦ h.isFunction⟩
  refine ⟨(⋃₀ ⋃₀ f).sep fun a ↦ ∃ b, pair a b ∈ f, (⋃₀ ⋃₀ f).sep fun b ↦ ∃ a, pair a b ∈ f,
    ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩⟩
  · obtain ⟨a, b, rfl⟩ := hf.exists_pair_eq hp
    exact pair_mem_prod.2 ⟨mem_sep.2 ⟨mem_sUnion_sUnion_of_pair_mem_left hp, b, hp⟩,
      mem_sep.2 ⟨mem_sUnion_sUnion_of_pair_mem_right hp, a, hp⟩⟩
  · obtain ⟨-, b, hab⟩ := mem_sep.1 ha
    exact ⟨b, hab, fun b' hb' ↦ hf.eq_of_pair_mem hb' hab⟩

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

end ZFSet
