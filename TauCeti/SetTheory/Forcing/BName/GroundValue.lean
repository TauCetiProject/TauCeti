/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.BName.Check
public import TauCeti.SetTheory.Forcing.BName.Separated
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.RegularCompletion.Antichain

/-!
# Names for members of a ground set and their possible values

Let `τ` be a Boolean-weighted name over a frame `B` and `x` a pre-set, a ground set of the
Boolean-valued universe through its canonical name `x.toBName`. The truth value of `τ ∈ x.toBName`
is the join of the values `⟦τ = y.toBName⟧` over the members `y` of `x`
(`TauCeti.Forcing.BName.memVal_toBName_eq_iSup`). These values behave like the cells of a
partition: two members of `x` give the same value when they are equivalent, and disjoint values
when they are not, because canonical names of inequivalent pre-sets have Boolean equality `⊥`.
Choosing one member of `x` in each class of members `y` whose value meets a given truth value
`b ≤ ⟦τ ∈ x.toBName⟧` gives a sub-pre-set `y ⊆ x` of *possible values of `τ` below `b`*, with
`b ≤ ⟦τ ∈ y.toBName⟧`, whose members carry pairwise disjoint nonzero values. These values form an
antichain of `B`, so a chain condition on `B` bounds the number of possible values: when every
antichain of nonzero elements of `B` has cardinality less than `κ`, the members of `y` number
fewer than `κ`, and when `B` has the countable chain condition, `y` is countable.

For a completion map `e : P → B` of a preorder of forcing conditions into a complete Boolean
algebra, `e p ≤ ⟦τ ∈ y.toBName⟧` says that the conditions whose image lies below
`⟦τ = z.toBName⟧` for some member `z` of `y` are dense below `p`
(`TauCeti.Forcing.CompletionMap.apply_le_iSup_iff`). So if `P` is ccc and `e p` lies below
`⟦τ ∈ x.toBName⟧`, there is a countable `y ⊆ x` such that densely many strengthenings of `p` decide
the value of `τ` to be a member of `y`. This is the Boolean form of the deciding-antichain argument
by which a forcing with a chain condition preserves cardinals: a name for a member of a ground set
has few possible values. Countability, and the chain conditions, are external here.

## Main declarations

* `TauCeti.Forcing.BName.eqVal_toBName_eq_of_equiv`,
  `TauCeti.Forcing.BName.disjoint_eqVal_toBName_of_not_equiv`: the values `⟦τ = y.toBName⟧` agree
  on equivalent pre-sets and are disjoint on inequivalent ones.
* `TauCeti.Forcing.BName.exists_subset_pairwise_disjoint_le_memVal`: the possible values of `τ`
  below `b` in `x`, one member in each class, with pairwise disjoint values meeting `b`.
* `TauCeti.Forcing.BName.exists_subset_lift_mk_lt_le_memVal`,
  `TauCeti.Forcing.BName.exists_subset_countable_le_memVal`: a chain condition on `B` bounds the
  number of possible values.
* `TauCeti.Forcing.IsCCC.exists_subset_countable_forall_le_exists_le`: for a ccc preorder of
  conditions, a name forced below `p` to lie in `x.toBName` has a countable set of possible values,
  one of which is decided densely below `p`.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (canonical names
  in Boolean-valued models, and the preservation of cardinals by forcing with a ccc complete Boolean
  algebra).
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, Lemma 5.5 (a ccc forcing approximates functions into the ground by countable
  sets of possible values).
-/

public section

universe u v w

open Cardinal

namespace TauCeti.Forcing

namespace BName

variable {B : Type v}

section Frame

variable [Order.Frame B] (τ : BName.{v, w} B) {x y : PSet.{w}} {b : B}

/-- Equivalent pre-sets give the same Boolean equality with a name `τ`. -/
theorem eqVal_toBName_eq_of_equiv (h : x.Equiv y) :
    eqVal τ x.toBName = eqVal τ y.toBName :=
  eqVal_eq_of_eqVal_eq_top (eqVal_self τ) (eqVal_toBName_of_equiv h)

/-- Inequivalent pre-sets give disjoint Boolean equalities with a name `τ`: `τ` cannot equal both
canonical names at once. -/
theorem disjoint_eqVal_toBName_of_not_equiv (h : ¬x.Equiv y) :
    Disjoint (eqVal τ x.toBName) (eqVal τ y.toBName) := by
  rw [disjoint_iff_inf_le, eqVal_comm τ]
  exact (eqVal_trans _ τ _).trans (eqVal_toBName_of_not_equiv h).le

/-- Membership of a name `τ` in canonical names is monotone in the pre-set. -/
theorem memVal_toBName_mono (h : x ⊆ y) : memVal τ x.toBName ≤ memVal τ y.toBName := by
  rw [memVal_toBName_eq_iSup, memVal_toBName_eq_iSup]
  refine iSup_le fun a ↦ ?_
  obtain ⟨a', ha'⟩ := h a
  exact le_iSup_of_le a' (eqVal_toBName_eq_of_equiv τ ha').le

/-- The Boolean equalities of a name `τ` with the canonical names of two pre-sets are equal or
disjoint. -/
theorem eqVal_toBName_eq_or_disjoint (x y : PSet.{w}) :
    eqVal τ x.toBName = eqVal τ y.toBName ∨ Disjoint (eqVal τ x.toBName) (eqVal τ y.toBName) :=
  (em (x.Equiv y)).imp (eqVal_toBName_eq_of_equiv τ) (disjoint_eqVal_toBName_of_not_equiv τ)

/-- The possible values of a name `τ` below `b` in a pre-set `x`: if `b ≤ ⟦τ ∈ x.toBName⟧`, there
is a sub-pre-set `y ⊆ x` with `b ≤ ⟦τ ∈ y.toBName⟧` whose members `z` have values
`⟦τ = z.toBName⟧` meeting `b` and pairwise disjoint. In particular these values form an antichain of
nonzero elements of `B`, indexed injectively by the members of `y`. -/
theorem exists_subset_pairwise_disjoint_le_memVal (hb : b ≤ memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ b ≤ memVal τ y.toBName ∧
      (∀ a, ¬Disjoint b (eqVal τ (y.Func a).toBName)) ∧
        Pairwise fun a a' ↦
          Disjoint (eqVal τ (y.Func a).toBName) (eqVal τ (y.Func a').toBName) := by
  set c : x.Type → B := fun a ↦ eqVal τ (x.Func a).toBName
  -- Keep one index in each class of indices with the same value meeting `b`.
  obtain ⟨s, hsS, hs⟩ := Set.exists_subset_bijOn {a | ¬Disjoint b (c a)} c
  refine ⟨⟨s, fun a ↦ x.Func a⟩, fun a ↦ ⟨a.val, PSet.Equiv.refl _⟩, ?_, fun a ↦ hsS a.property,
    fun a a' haa' ↦ ?_⟩
  · rw [memVal_toBName_eq_iSup, ← inf_eq_left.2 hb, memVal_toBName_eq_iSup, inf_iSup_eq]
    refine iSup_le fun a ↦ ?_
    by_cases ha : Disjoint b (c a)
    · exact ha.eq_bot.trans_le bot_le
    · obtain ⟨a', ha', hca'⟩ := hs.surjOn ⟨a, ha, rfl⟩
      exact inf_le_right.trans (le_iSup_of_le ⟨a', ha'⟩ hca'.ge)
  · refine (eqVal_toBName_eq_or_disjoint τ _ _).resolve_left fun h ↦ haa' (Subtype.ext ?_)
    exact hs.injOn a.property a'.property h

/-- If every antichain of nonzero elements of `B` has cardinality less than `κ`, a name `τ` has
fewer than `κ` possible values below `b` in a pre-set `x`: if `b ≤ ⟦τ ∈ x.toBName⟧`, there is a
sub-pre-set `y ⊆ x` with fewer than `κ` members such that `b ≤ ⟦τ ∈ y.toBName⟧`. -/
theorem exists_subset_lift_mk_lt_le_memVal {κ : Cardinal.{max v w}}
    (hκ : ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → lift.{w} #S < κ)
    (hb : b ≤ memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{v} #y.Type < κ ∧ b ≤ memVal τ y.toBName := by
  obtain ⟨y, hyx, hby, hne, hd⟩ := exists_subset_pairwise_disjoint_le_memVal τ hb
  have hne' (a) : eqVal τ (y.Func a).toBName ≠ ⊥ := fun h ↦ hne a (h ▸ disjoint_bot_right)
  refine ⟨y, hyx, ?_, hby⟩
  rw [← mk_range_eq_of_injective (pairwise_ne_iff_injective.1 fun a a' h ↦ (hd h).ne (hne' a))]
  refine hκ _ (fun ⟨a, ha⟩ ↦ hne' a ha) ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ h
  exact hd fun h' ↦ h (h' ▸ rfl)

/-- If every antichain of nonzero elements of `B` is countable, a name `τ` has countably many
possible values below `b` in a pre-set `x`: if `b ≤ ⟦τ ∈ x.toBName⟧`, there is a countable
sub-pre-set `y ⊆ x` such that `b ≤ ⟦τ ∈ y.toBName⟧`. -/
theorem exists_subset_countable_le_memVal
    (hB : ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable)
    (hb : b ≤ memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ Countable y.Type ∧ b ≤ memVal τ y.toBName := by
  have hB' (S : Set B) (hS : ⊥ ∉ S) (hd : S.PairwiseDisjoint id) : lift.{w} #S < ℵ₁ := by
    simpa only [lt_aleph_one_iff, lift_le_aleph0, le_aleph0_iff_set_countable] using hB S hS hd
  obtain ⟨y, hyx, hy, hby⟩ := exists_subset_lift_mk_lt_le_memVal τ hB' hb
  rw [lt_aleph_one_iff, lift_le_aleph0, mk_le_aleph0_iff] at hy
  exact ⟨y, hyx, hy, hby⟩

/-- If every antichain of nonzero elements of `B` is countable, a family `τ` of names indexed by
`ι` has at most `#ι * ℵ₀` possible values below `b` in a pre-set `x`: if `b ≤ ⟦τ i ∈ x.toBName⟧`
for every `i`, there is a sub-pre-set `y ⊆ x` with at most `#ι * ℵ₀` members such that
`b ≤ ⟦τ i ∈ y.toBName⟧` for every `i`. -/
theorem exists_subset_mk_le_forall_le_memVal {ι : Type w} (τ : ι → BName.{v, w} B)
    (hB : ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable)
    (hb : ∀ i, b ≤ memVal (τ i) x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ #y.Type ≤ #ι * ℵ₀ ∧ ∀ i, b ≤ memVal (τ i) y.toBName := by
  choose y hyx hy hby using fun i ↦ exists_subset_countable_le_memVal (τ i) hB (hb i)
  -- The union of the `y i`, as the pre-set indexed by the members of all of them.
  refine ⟨⟨Σ i, (y i).Type, fun p ↦ (y p.fst).Func p.snd⟩, fun ⟨i, a⟩ ↦ hyx i a, ?_,
    fun i ↦ (hby i).trans ?_⟩
  · rw [← sum_const']
    exact (mk_sigma _).trans_le (sum_le_sum _ _ fun i ↦ mk_le_aleph0_iff.2 (hy i))
  · exact memVal_toBName_mono _ fun a ↦ ⟨⟨i, a⟩, PSet.Equiv.refl _⟩

end Frame

end BName

/-- For a ccc preorder `P` of conditions with a completion map `e` into a complete Boolean algebra,
a name `τ` whose membership in the canonical name of a pre-set `x` lies above `e p` has a countable
set of possible values: there is a countable `y ⊆ x` such that the conditions whose image lies below
`⟦τ = z.toBName⟧` for some member `z` of `y` are dense below `p`. Countability is external. -/
theorem IsCCC.exists_subset_countable_forall_le_exists_le {P : Type u} {B : Type v} [Preorder P]
    [CompleteBooleanAlgebra B] (hP : IsCCC P) (e : CompletionMap P B) {τ : BName.{v, w} B}
    {x : PSet.{w}} {p : P} (hp : e p ≤ BName.memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ Countable y.Type ∧
      ∀ q ≤ p, ∃ r ≤ q, ∃ a, e r ≤ BName.eqVal τ (y.Func a).toBName := by
  obtain ⟨y, hyx, hy, hpy⟩ := BName.exists_subset_countable_le_memVal τ
    (e.forall_isAntichain_countable_iff.1 (isCCC_iff.1 hP)) hp
  rw [BName.memVal_toBName_eq_iSup, e.apply_le_iSup_iff] at hpy
  exact ⟨y, hyx, hy, hpy⟩

end TauCeti.Forcing
