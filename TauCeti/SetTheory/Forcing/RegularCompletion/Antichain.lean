/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Zorn
public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.RegularCompletion

/-!
# Antichains, predense sets and chain conditions in a Boolean completion

Let `e : CompletionMap P B` be a completion map of a preorder `P` of forcing conditions into a
Boolean algebra `B`, for instance the canonical map `P → RO(P)`. This file translates the
combinatorics of incompatibility in `P` into the order of `B`:

* two conditions are incompatible exactly when their images are disjoint, so the antichains of `P`
  (sets of pairwise incompatible conditions) are exactly the sets of conditions whose images are
  pairwise disjoint, and the completion map is injective on each of them;
* when `B` is complete, a set `A` of conditions is predense below `p` (every strengthening of `p`
  is compatible with a member of `A`) exactly when the image of `p` lies below the supremum of the
  images of `A`, and `A` is predense exactly when that supremum is `⊤`;
* when `B` is complete, every element `b` is the supremum of the images of an antichain of
  conditions, namely of an antichain maximal among the conditions whose image lies below `b`; such
  refining antichains are what a translation of Boolean-weighted names into poset names replaces
  each weight by, and they are small when every antichain is, for instance under a chain condition
  or when `P` or `B` is small;
* the antichains of `P` and the antichains of nonzero elements of `B` have the same cardinalities,
  so `P` satisfies the `κ`-chain condition if and only if the nonzero elements of `B` do, and in
  particular `P` is ccc if and only if every antichain of nonzero elements of `B` is countable.

Throughout, antichains of conditions are antichains for the compatibility relation
`fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q`, written out explicitly, and antichains of elements of `B` are sets
of nonzero, pairwise disjoint elements.

## Main declarations

* `TauCeti.Forcing.CompletionMap.disjoint_iff`: incompatible conditions are exactly those with
  disjoint images.
* `TauCeti.Forcing.CompletionMap.pairwiseDisjoint_iff_isAntichain`: antichains of conditions are
  the sets with pairwise disjoint images.
* `TauCeti.Forcing.CompletionMap.iSup₂_eq_top_iff`: predensity in terms of suprema. Predensity
  below a condition is `TauCeti.Forcing.CompletionMap.le_iSup₂_iff`.
* `TauCeti.Forcing.CompletionMap.forall_isAntichain_small`: antichains of conditions are small when
  `B` is.
* `TauCeti.Forcing.CompletionMap.exists_isAntichain_iSup₂_eq`,
  `TauCeti.Forcing.CompletionMap.exists_pairwise_iSup_eq_of_small`: every element is the supremum
  of the images of an antichain of conditions, indexed in a given universe when antichains are
  small there.
* `TauCeti.Forcing.CompletionMap.forall_isAntichain_lift_mk_lt_iff`: the `κ`-chain condition of
  `P` is that of the nonzero elements of `B`.
* `TauCeti.Forcing.CompletionMap.forall_isAntichain_countable_iff`: the countable chain condition
  of `P` is that of the nonzero elements of `B`.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII.
-/

public section

universe u v w

open Cardinal Set

namespace TauCeti.Forcing

namespace CompletionMap

variable {P : Type u} {B : Type v} [Preorder P]

section BooleanAlgebra

variable [BooleanAlgebra B] (e : CompletionMap P B) {p q : P} {A : Set P}

/-- Two conditions are incompatible if and only if their images are disjoint. -/
theorem disjoint_iff : Disjoint (e p) (e q) ↔ ¬∃ r, r ≤ p ∧ r ≤ q := by
  rw [← e.inf_ne_bot_iff, _root_.disjoint_iff, not_not]

/-- A set of conditions is an antichain for compatibility if and only if its images are pairwise
disjoint. -/
theorem pairwiseDisjoint_iff_isAntichain :
    A.PairwiseDisjoint e ↔ IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A :=
  ⟨fun h _ ha _ hb hab ↦ e.disjoint_iff.1 (h ha hb hab),
    fun h _ ha _ hb hab ↦ e.disjoint_iff.2 (h ha hb hab)⟩

/-- A completion map is injective on every antichain of conditions. -/
theorem injOn_of_isAntichain (hA : IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A) :
    A.InjOn e := by
  intro p hp q hq hpq
  by_contra hne
  exact (e.disjoint_iff.2 (hA hp hq hne)).ne (e.ne_bot p) hpq

include e in
/-- When `B` is `w`-small, so is every antichain of conditions, since a completion map is injective
on it. -/
theorem forall_isAntichain_small [Small.{w} B] :
    ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → Small.{w} A :=
  fun _ hA ↦ small_of_injective (e.injOn_of_isAntichain hA).injective

/-- Zero is not the image of a condition. -/
theorem bot_notMem_image (A : Set P) : ⊥ ∉ e '' A :=
  fun ⟨p, _, hp⟩ ↦ e.ne_bot p hp

/-- The image of an antichain of conditions is pairwise disjoint. -/
theorem pairwiseDisjoint_image_of_isAntichain
    (hA : IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A) : (e '' A).PairwiseDisjoint id := by
  rw [(e.injOn_of_isAntichain hA).pairwiseDisjoint_image]
  exact e.pairwiseDisjoint_iff_isAntichain.2 hA

/-- The image of an antichain of conditions has the same cardinality as the antichain. -/
theorem lift_mk_image_of_isAntichain (hA : IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A) :
    lift.{u} #(e '' A) = lift.{v} #A :=
  mk_image_eq_of_injOn_lift _ _ (e.injOn_of_isAntichain hA)

include e in
/-- For every antichain `S` of nonzero elements of `B` there is an antichain of conditions of the
same cardinality. -/
theorem exists_isAntichain_lift_mk_eq {S : Set B} (hS : ⊥ ∉ S) (hd : S.PairwiseDisjoint id) :
    ∃ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧ lift.{v} #A = lift.{u} #S := by
  choose f hf using fun b : S ↦ e.exists_le (b := b) fun h ↦ hS (h ▸ b.property)
  -- Distinct members of `S` give conditions with disjoint, hence distinct, images.
  have hdisj : Pairwise fun b c : S ↦ Disjoint (e (f b)) (e (f c)) :=
    fun b c hbc ↦ (hd b.property c.property (Subtype.coe_ne_coe.2 hbc)).mono (hf b) (hf c)
  have hinj : Function.Injective f := pairwise_ne_iff_injective.1 fun b c hbc h ↦
    (hdisj hbc).ne (e.ne_bot _) (congrArg e h)
  refine ⟨Set.range f, ?_, mk_range_eq_of_injective hinj⟩
  rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ hne
  exact e.disjoint_iff.1 (hdisj fun h ↦ hne (congrArg f h))

include e in
/-- The `κ`-chain condition is invariant under completion maps: every antichain of conditions has
cardinality less than `κ` if and only if every antichain of nonzero elements of `B` does. -/
theorem forall_isAntichain_lift_mk_lt_iff (κ : Cardinal.{max u v}) :
    (∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → lift.{v} #A < κ) ↔
      ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → lift.{u} #S < κ := by
  refine ⟨fun h S hS hd ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨A, hA, hAS⟩ := e.exists_isAntichain_lift_mk_eq hS hd
    exact hAS ▸ h A hA
  · exact e.lift_mk_image_of_isAntichain hA ▸
      h _ (e.bot_notMem_image A) (e.pairwiseDisjoint_image_of_isAntichain hA)

include e in
/-- The countable chain condition is invariant under completion maps: every antichain of
conditions is countable if and only if every antichain of nonzero elements of `B` is. -/
theorem forall_isAntichain_countable_iff :
    (∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → A.Countable) ↔
      ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable := by
  simpa only [lt_aleph_one_iff, lift_le_aleph0, le_aleph0_iff_set_countable] using
    e.forall_isAntichain_lift_mk_lt_iff ℵ₁

end BooleanAlgebra

section CompleteBooleanAlgebra

variable [CompleteBooleanAlgebra B] (e : CompletionMap P B) {A : Set P}

/-- A set `A` of conditions is predense, in the sense that every condition is compatible with a
member of `A`, if and only if the images of the members of `A` have supremum `⊤`. -/
theorem iSup₂_eq_top_iff : ⨆ a ∈ A, e a = ⊤ ↔ ∀ p, ∃ a ∈ A, ∃ r, r ≤ p ∧ r ≤ a := by
  refine ⟨fun h p ↦ ?_, fun h ↦ top_unique (e.le_of_forall_le_imp_le fun p _ ↦ ?_)⟩
  · exact e.le_iSup₂_iff.1 (h ▸ le_top) p le_rfl
  · exact e.le_iSup₂_iff.2 fun r _ ↦ h r

/-- **Refining antichains.** Every element `b` is the supremum of the images of an antichain of
conditions: an antichain maximal among the conditions whose image lies below `b`. For `b = ⊥` it is
empty. -/
theorem exists_isAntichain_iSup₂_eq (b : B) :
    ∃ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧ ⨆ a ∈ A, e a = b := by
  obtain ⟨A, hA⟩ := zorn_subset {A : Set P | (∀ a ∈ A, e a ≤ b) ∧ A.PairwiseDisjoint e}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨fun a ⟨s, hs, ha⟩ ↦ (hc hs).1 a ha,
      (pairwiseDisjoint_sUnion hchain.directedOn).2 fun s hs ↦ (hc hs).2⟩,
      fun _ hs ↦ subset_sUnion_of_mem hs⟩
  refine ⟨A, e.pairwiseDisjoint_iff_isAntichain.1 hA.prop.2, le_antisymm (iSup₂_le hA.prop.1)
    (e.le_of_forall_le_imp_le fun p hp ↦ e.le_iSup₂_iff.2 fun r hr ↦ ?_)⟩
  -- Otherwise the strengthening `r` of `p` is incompatible with every member of `A`, so it could
  -- be added to `A`; by maximality it is a member, but it is compatible with itself.
  by_contra! h
  have hins : insert r A ∈ {A : Set P | (∀ a ∈ A, e a ≤ b) ∧ A.PairwiseDisjoint e} :=
    ⟨forall_mem_insert.2 ⟨(OrderHomClass.mono e hr).trans hp, hA.prop.1⟩,
      hA.prop.2.insert fun a ha _ ↦ e.disjoint_iff.2 fun ⟨s, hsr, hsa⟩ ↦ h a ha s hsr hsa⟩
  have hrA : r ∈ A := hA.eq_of_subset hins (subset_insert r A) ▸ mem_insert r A
  exact h r hrA r le_rfl le_rfl

/-- If every antichain of conditions is `w`-small, then every element `b` is the supremum of the
images of a family of pairwise incompatible conditions indexed by a type in the universe `w`. The
hypothesis holds when `P` is `w`-small (`TauCeti.Forcing.forall_isAntichain_small`), when `B` is
(`TauCeti.Forcing.CompletionMap.forall_isAntichain_small`), and under the countable chain condition
(`TauCeti.Forcing.IsCCC.forall_isAntichain_small`). -/
theorem exists_pairwise_iSup_eq_of_small
    (h : ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → Small.{w} A) (b : B) :
    ∃ (ι : Type w) (r : ι → P), Pairwise (fun j k ↦ ¬∃ s, s ≤ r j ∧ s ≤ r k) ∧
      ⨆ j, e (r j) = b := by
  obtain ⟨A, hA, hAb⟩ := e.exists_isAntichain_iSup₂_eq b
  have := h A hA
  refine ⟨Shrink.{w} A, fun j ↦ ((equivShrink A).symm j).val, fun j k hjk ↦
    hA (Subtype.prop _) (Subtype.prop _) fun h ↦ hjk ((equivShrink A).symm.injective
      (Subtype.ext h)), ?_⟩
  rw [(equivShrink A).symm.surjective.iSup_comp fun a : A ↦ e a, ← hAb, iSup_subtype']

end CompleteBooleanAlgebra

end CompletionMap

end TauCeti.Forcing
