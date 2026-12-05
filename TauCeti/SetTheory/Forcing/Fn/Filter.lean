/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.PFilter
public import TauCeti.SetTheory.Forcing.Fn

/-!
# Filters of finite partial functions and their unions

A filter `G` of the forcing conditions `Fn I A` of finite partial functions is a nonempty set of
conditions that is closed under weakening and in which any two members have a common
strengthening in `G`. Any two members of a filter agree on their common domain, so the union of
the members of a filter is a partial function, defined at `i` with value `a` exactly when some
member of `G` is. Conversely, the finite restrictions of a partial function `f`, that is, the
finite partial functions all of whose values are values of `f`, form a filter. These two
constructions are inverse to each other (`TauCeti.Forcing.Fn.pfilterEquiv`): a filter consists
of exactly the finite restrictions of its union, and every partial function is the union of the
filter of its finite restrictions.

This is how the generic object of finite-condition forcing is obtained: the union of a
sufficiently generic filter. Its properties are controlled by dense sets of conditions. For
inhabited `A i`, the requirement to be defined at the coordinate `i` is dense, and a filter meets
all of these requirements exactly when its union is total. For finite partial functions with
values in `B` on an infinite coordinate type, the requirement that a given value `b` occur is
dense, and a filter meets all of these requirements exactly when every value occurs in its
union. A filter meeting both kinds of requirement therefore has as its union a surjection
`I → B`.

## Main declarations

* `TauCeti.Forcing.Fn.lookup_eq_lookup_of_mem`: members of a filter agree on their common domain;
  `TauCeti.Forcing.Fn.union_mem`: a filter is closed under unions of its members.
* `TauCeti.Forcing.Fn.pfilterEquiv`: filters of finite partial functions correspond to partial
  functions, by taking unions (`TauCeti.Forcing.Fn.pfilterEquiv_apply_eq_some_iff`) and finite
  restrictions (`TauCeti.Forcing.Fn.mem_pfilterEquiv_symm_iff`).
* `TauCeti.Forcing.Fn.mem_iff_forall_lookup_eq_some`: a filter consists of exactly the finite
  restrictions of its union.
* `TauCeti.Forcing.Fn.isCoinitial_setOf_mem_dom_iff`: the requirement to be defined at `i` is
  dense exactly when `A i` is nonempty;
  `TauCeti.Forcing.Fn.exists_forall_pfilterEquiv_apply_eq_some_iff`: a filter meets every such
  requirement exactly when its union is a total function.
* `TauCeti.Forcing.Fn.isCoinitial_setOf_exists_lookup_eq_some`: on an infinite coordinate type,
  the requirement that a value occur is dense;
  `TauCeti.Forcing.Fn.exists_surjective_forall_pfilterEquiv_apply_eq_some`: a filter meeting
  every coordinate and value requirement has a surjection as its union.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §5 (generic unions of finite partial functions).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

namespace TauCeti.Forcing.Fn

universe u v w

variable {I : Type u} {A : I → Type v} {p q : Fn I A} {i : I} {G : Order.PFilter (Fn I A)}

/-! ### Requirements on the domain and range -/

/-- The requirement to be defined at the coordinate `i` is closed under strengthening. -/
theorem isLowerSet_setOf_mem_dom (i : I) : IsLowerSet {p : Fn I A | i ∈ p.dom} :=
  fun _ _ h hp ↦ dom_antitone h hp

/-- The requirement to be defined at the coordinate `i` is dense exactly when there is a value
at `i`. -/
theorem isCoinitial_setOf_mem_dom_iff : IsCoinitial {p : Fn I A | i ∈ p.dom} ↔ Nonempty (A i) := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨a⟩ p ↦ ?_⟩
  · obtain ⟨p, hp, -⟩ := h ⊤
    obtain ⟨a, -⟩ := mem_dom_iff.1 hp
    exact ⟨a⟩
  · by_cases hp : i ∈ p.dom
    · exact ⟨p, hp, le_rfl⟩
    · exact ⟨single i a ∪ p, by simp, single_union_le hp⟩

theorem isCoinitial_setOf_mem_dom [Nonempty (A i)] : IsCoinitial {p : Fn I A | i ∈ p.dom} :=
  isCoinitial_setOf_mem_dom_iff.2 ‹_›

section DecidableEq

variable [DecidableEq I]

variable {B : Type w}

/-- The requirement that the value `b` occur is closed under strengthening. -/
theorem isLowerSet_setOf_exists_lookup_eq_some (b : B) :
    IsLowerSet {p : Fn I (fun _ ↦ B) | ∃ i, p.lookup i = some b} :=
  fun _ _ h ⟨i, hi⟩ ↦ ⟨i, lookup_eq_some_of_le h hi⟩

/-- On an infinite type of coordinates, the requirement that the value `b` occur is dense. -/
theorem isCoinitial_setOf_exists_lookup_eq_some [Infinite I] (b : B) :
    IsCoinitial {p : Fn I (fun _ ↦ B) | ∃ i, p.lookup i = some b} := by
  intro p
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset p.dom
  exact ⟨single i b ∪ p, ⟨i, by simp [lookup_union]⟩, single_union_le hi⟩

/-! ### Closure properties of filters -/

/-- Two members of a filter agree on their common domain. -/
theorem lookup_eq_lookup_of_mem (hp : p ∈ G) (hq : q ∈ G) (hip : i ∈ p.dom) (hiq : i ∈ q.dom) :
    p.lookup i = q.lookup i := by
  obtain ⟨r, -, hrp, hrq⟩ := G.directed p hp q hq
  exact exists_le_and_le_iff.1 ⟨r, hrp, hrq⟩ i hip hiq

/-- A filter is closed under unions of its members. -/
theorem union_mem (hp : p ∈ G) (hq : q ∈ G) : p ∪ q ∈ G := by
  obtain ⟨r, hr, hrp, hrq⟩ := G.directed p hp q hq
  exact G.mem_of_le ((le_union_iff (exists_le_and_le_iff.1 ⟨r, hrp, hrq⟩)).2 ⟨hrp, hrq⟩) hr

/-- A filter is closed under restrictions of its members. -/
theorem restrict_mem (s : Set I) [DecidablePred (· ∈ s)] (hp : p ∈ G) : p.restrict s ∈ G :=
  G.mem_of_le (le_restrict s p) hp

/-- A filter contains each single value of its members. -/
theorem single_mem {a : A i} (hp : p ∈ G) (h : p.lookup i = some a) : single i a ∈ G :=
  G.mem_of_le (le_single_iff.2 h) hp

/-- A finite partial function each of whose values is a value of some member of a filter belongs
to the filter. -/
theorem mem_of_forall_lookup_eq_some
    (h : ∀ i a, p.lookup i = some a → ∃ q ∈ G, q.lookup i = some a) : p ∈ G := by
  suffices ∀ s : Finset I, s ⊆ p.dom → ∃ r ∈ G, ∀ i ∈ s, r.lookup i = p.lookup i by
    obtain ⟨r, hr, hrp⟩ := this p.dom subset_rfl
    exact G.mem_of_le (le_iff_forall_mem_dom.2 hrp) hr
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨⊤, Order.PFilter.top_mem, by simp⟩
  | insert j s _ ih =>
    intro hs
    obtain ⟨r, hr, hrs⟩ := ih ((Finset.subset_insert j s).trans hs)
    obtain ⟨a, ha⟩ := mem_dom_iff.1 (hs (Finset.mem_insert_self j s))
    obtain ⟨q, hq, hqa⟩ := h j a ha
    obtain ⟨t, ht, htr, htq⟩ := G.directed r hr q hq
    refine ⟨t, ht, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [ha, lookup_eq_some_of_le htq hqa]
    · obtain ⟨b, hb⟩ := mem_dom_iff.1 (hs (Finset.mem_insert_of_mem hi))
      rw [hb, lookup_eq_some_of_le htr ((hrs i hi).trans hb)]

/-! ### Filters and partial functions -/

/-- The finite restrictions of a partial function `f`, the finite partial functions all of whose
values are values of `f`, form a filter. -/
theorem isPFilter_setOf_forall_lookup_eq_some (f : ∀ i, Option (A i)) :
    Order.IsPFilter {p : Fn I A | ∀ i a, p.lookup i = some a → f i = some a} := by
  refine .of_def ⟨⊤, by simp⟩ (fun p hp q hq ↦ ?_)
    fun hpq hp i a ha ↦ hp i a (lookup_eq_some_of_le hpq ha)
  have hpq : ∀ i ∈ p.dom, i ∈ q.dom → p.lookup i = q.lookup i := fun i hip hiq ↦ by
    obtain ⟨a, ha⟩ := mem_dom_iff.1 hip
    obtain ⟨b, hb⟩ := mem_dom_iff.1 hiq
    rw [ha, hb, ← hp i a ha, ← hq i b hb]
  refine ⟨p ∪ q, fun i a ha ↦ ?_, union_le_left p q, union_le_right_iff.2 hpq⟩
  rw [lookup_union] at ha
  split_ifs at ha
  exacts [hp i a ha, hq i a ha]

/-- The finite restrictions of a partial function `f`, as a filter. -/
private def restrictionPFilter (f : ∀ i, Option (A i)) : Order.PFilter (Fn I A) :=
  Order.IsPFilter.toPFilter (F := {p | ∀ s ∈ p.toFinmap.entries, f s.1 = some s.2}) <| by
    classical
    convert isPFilter_setOf_forall_lookup_eq_some f using 1
    exact Set.ext fun p ↦ ⟨fun h i a ha ↦ h ⟨i, a⟩ (lookup_eq_some_iff.1 ha),
      fun h s hs ↦ h s.1 s.2 (lookup_eq_some_iff.2 hs)⟩

private theorem mem_restrictionPFilter_iff {f : ∀ i, Option (A i)} :
    p ∈ restrictionPFilter f ↔ ∀ i a, p.lookup i = some a → f i = some a := by
  simp only [lookup_eq_some_iff]
  exact ⟨fun h i a ↦ h ⟨i, a⟩, fun h s ↦ h s.1 s.2⟩

open scoped Classical in
/-- The union of the members of a filter, as a partial function. -/
private noncomputable def pfilterUnion (G : Order.PFilter (Fn I A)) (i : I) : Option (A i) :=
  if h : ∃ a, ∃ p ∈ G, (⟨i, a⟩ : Sigma A) ∈ p.toFinmap.entries then some h.choose else none

private theorem pfilterUnion_eq_some_iff {a : A i} :
    pfilterUnion G i = some a ↔ ∃ p ∈ G, p.lookup i = some a := by
  unfold pfilterUnion
  split_ifs with h
  · obtain ⟨q, hq, hqa⟩ := h.choose_spec
    rw [← lookup_eq_some_iff] at hqa
    refine ⟨fun ha ↦ ⟨q, hq, Option.some_inj.1 ha ▸ hqa⟩, fun ⟨p, hp, hpa⟩ ↦ ?_⟩
    have := lookup_eq_lookup_of_mem hq hp (mem_dom_of_lookup_eq_some hqa)
      (mem_dom_of_lookup_eq_some hpa)
    rw [hqa, hpa] at this
    exact this
  · simpa using fun p hp hpa ↦ h ⟨a, p, hp, lookup_eq_some_iff.1 hpa⟩

/-- Filters of finite partial functions correspond to partial functions. A filter `G` is sent to
the union of its members, the partial function whose values are the values of the members of `G`
(`TauCeti.Forcing.Fn.pfilterEquiv_apply_eq_some_iff`), and a partial function `f` is sent to the
filter of its finite restrictions (`TauCeti.Forcing.Fn.mem_pfilterEquiv_symm_iff`). -/
noncomputable def pfilterEquiv : Order.PFilter (Fn I A) ≃ ∀ i, Option (A i) where
  toFun := pfilterUnion
  invFun := restrictionPFilter
  left_inv G := by
    classical
    exact Order.PFilter.ext _ _ <| Set.ext fun p ↦ mem_restrictionPFilter_iff.trans
      ⟨fun hp ↦ mem_of_forall_lookup_eq_some fun i a ha ↦ pfilterUnion_eq_some_iff.1 (hp i a ha),
        fun hp i a ha ↦ pfilterUnion_eq_some_iff.2 ⟨p, hp, ha⟩⟩
  right_inv f := by
    classical
    refine funext fun i ↦ Option.ext fun a ↦ pfilterUnion_eq_some_iff.trans
      ⟨fun ⟨p, hp, ha⟩ ↦ mem_restrictionPFilter_iff.1 hp i a ha, fun ha ↦ ⟨single i a,
        mem_restrictionPFilter_iff.2 fun j b hb ↦ ?_, lookup_single_self i a⟩⟩
    obtain rfl : j = i := by simpa using mem_dom_of_lookup_eq_some hb
    rw [lookup_single_self, Option.some_inj] at hb
    rw [ha, hb]

private theorem pfilterEquiv_apply (G : Order.PFilter (Fn I A)) : pfilterEquiv G = pfilterUnion G :=
  rfl

private theorem pfilterEquiv_symm_apply (f : ∀ i, Option (A i)) :
    pfilterEquiv.symm f = restrictionPFilter f :=
  rfl

/-- The union of a filter takes the value `a` at `i` exactly when some member of the filter
does. -/
theorem pfilterEquiv_apply_eq_some_iff {a : A i} :
    pfilterEquiv G i = some a ↔ ∃ p ∈ G, p.lookup i = some a := by
  rw [pfilterEquiv_apply, pfilterUnion_eq_some_iff]

/-- The union of a filter is defined at `i` exactly when some member of the filter is. -/
theorem isSome_pfilterEquiv_apply_iff : (pfilterEquiv G i).isSome ↔ ∃ p ∈ G, i ∈ p.dom := by
  classical
  simp only [Option.isSome_iff_exists, pfilterEquiv_apply_eq_some_iff, mem_dom_iff]
  exact ⟨fun ⟨a, p, hp, ha⟩ ↦ ⟨p, hp, a, ha⟩, fun ⟨p, hp, a, ha⟩ ↦ ⟨a, p, hp, ha⟩⟩

/-- The filter of finite restrictions of a partial function `f` consists of exactly the finite
partial functions all of whose values are values of `f`. -/
@[simp]
theorem mem_pfilterEquiv_symm_iff {f : ∀ i, Option (A i)} :
    p ∈ pfilterEquiv.symm f ↔ ∀ i a, p.lookup i = some a → f i = some a := by
  rw [pfilterEquiv_symm_apply, mem_restrictionPFilter_iff]

/-- A filter consists of exactly the finite restrictions of its union. -/
theorem mem_iff_forall_lookup_eq_some :
    p ∈ G ↔ ∀ i a, p.lookup i = some a → pfilterEquiv G i = some a := by
  conv_lhs => rw [← pfilterEquiv.symm_apply_apply G]
  exact mem_pfilterEquiv_symm_iff

/-- The values of the members of a filter are values of its union. -/
theorem pfilterEquiv_apply_eq_some_of_mem {a : A i} (hp : p ∈ G) (h : p.lookup i = some a) :
    pfilterEquiv G i = some a :=
  pfilterEquiv_apply_eq_some_iff.2 ⟨p, hp, h⟩

/-! ### Total and surjective unions -/

/-- A filter meets the requirement to be defined at each coordinate exactly when its union is a
total function. -/
theorem exists_forall_pfilterEquiv_apply_eq_some_iff :
    (∃ x : ∀ i, A i, ∀ i, pfilterEquiv G i = some (x i)) ↔ ∀ i, ∃ p ∈ G, i ∈ p.dom := by
  classical
  simp_rw [← isSome_pfilterEquiv_apply_iff, Option.isSome_iff_exists]
  exact ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, hx i⟩, fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

/-- A filter of finite partial functions with values in `B` meets the requirement that each value
`b` occur exactly when every value occurs in its union. -/
theorem forall_exists_pfilterEquiv_apply_eq_some_iff {G : Order.PFilter (Fn I (fun _ ↦ B))} :
    (∀ b, ∃ i, pfilterEquiv G i = some b) ↔ ∀ b, ∃ p ∈ G, ∃ i, p.lookup i = some b := by
  simp_rw [pfilterEquiv_apply_eq_some_iff]
  exact forall_congr' fun b ↦ ⟨fun ⟨i, p, hp, hi⟩ ↦ ⟨p, hp, i, hi⟩,
    fun ⟨p, hp, i, hi⟩ ↦ ⟨i, p, hp, hi⟩⟩

/-- A filter of finite partial functions with values in `B` that meets the requirement to be
defined at each coordinate and the requirement that each value occur has as its union a
surjection `I → B`. -/
theorem exists_surjective_forall_pfilterEquiv_apply_eq_some {G : Order.PFilter (Fn I (fun _ ↦ B))}
    (hdom : ∀ i, ∃ p ∈ G, i ∈ p.dom) (hran : ∀ b, ∃ p ∈ G, ∃ i, p.lookup i = some b) :
    ∃ x : I → B, Function.Surjective x ∧ ∀ i, pfilterEquiv G i = some (x i) := by
  obtain ⟨x, hx⟩ := exists_forall_pfilterEquiv_apply_eq_some_iff.2 hdom
  refine ⟨x, fun b ↦ ?_, hx⟩
  obtain ⟨i, hi⟩ := forall_exists_pfilterEquiv_apply_eq_some_iff.2 hran b
  exact ⟨i, Option.some_inj.1 ((hx i).symm.trans hi)⟩

end DecidableEq

end TauCeti.Forcing.Fn
