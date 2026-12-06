/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import TauCeti.SetTheory.Forcing.BName.Check
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.RegularCompletion.Antichain

/-!
# Names for members of a ground set and their possible values

Let `τ` be a Boolean-weighted name over a frame `B` and `x` a pre-set, a ground set of the
Boolean-valued universe through its canonical name `x.toBName`. The truth value of `τ ∈ x.toBName`
is the join of the values `⟦τ = y.toBName⟧` over the members `y` of `x`
(`TauCeti.Forcing.BName.memVal_toBName_eq_iSup`). These values behave like the cells of a
partition: two members of `x` give the same value when they are equivalent, and disjoint values
when they are not (`TauCeti.Forcing.BName.eqVal_toBName_eq_or_disjoint`). Choosing one member of
`x` in each class of members `y` whose value meets a given truth value `b ≤ ⟦τ ∈ x.toBName⟧` gives
a sub-pre-set `y ⊆ x` of *possible values of `τ` below `b`*, with `b ≤ ⟦τ ∈ y.toBName⟧`, whose
members carry pairwise disjoint nonzero values. These values form an antichain of `B`, and their
meets with `b` partition `b`. So a chain condition on `B` bounds the number of possible values:
when every antichain of nonzero elements of `B` has cardinality less than `κ`, the members of `y`
number fewer than `κ`, and when `B` has the countable chain condition, `y` is countable. For a
family of names indexed by `ι`, the union of these covers bounds the possible values of all of
them at once: by `#ι * μ` when antichains have cardinality at most `μ`, and by less than `κ` when
`κ` is regular, antichains have cardinality less than `κ` and `ι` has fewer than `κ` members.

For a completion map `e : P → B` of a preorder of forcing conditions into a complete Boolean
algebra, `e p ≤ ⟦τ ∈ y.toBName⟧` says that the conditions whose image lies below
`⟦τ = z.toBName⟧` for some member `z` of `y` are dense below `p`
(`TauCeti.Forcing.CompletionMap.apply_le_iSup_iff`). So if the antichains of conditions have
cardinality less than `κ` and `e p` lies below `⟦τ ∈ x.toBName⟧`, there is a sub-pre-set `y ⊆ x`
with fewer than `κ` members such that the conditions deciding the value of `τ` to be some member
of `y` are dense below `p`; the member may depend on the condition. For ccc, `y` is countable. This
is the Boolean form of the deciding-antichain argument by which a forcing with the `κ`-chain
condition, for `κ` regular, preserves the cardinals and cofinalities at least `κ`; in particular a
ccc forcing preserves all cardinals. Countability, and the chain conditions, are external here.

## Main declarations

* `TauCeti.Forcing.BName.exists_subset_pairwise_disjoint_eqVal_le_memVal`: the possible values of
  `τ` below `b` in `x`, one member in each class, with pairwise disjoint values meeting `b`.
* `TauCeti.Forcing.BName.iSup_inf_eqVal_toBName_eq`: the meets of `b` with these values have join
  `b`.
* `TauCeti.Forcing.BName.exists_subset_lift_mk_lt_le_memVal`,
  `TauCeti.Forcing.BName.exists_subset_lift_mk_le_le_memVal`,
  `TauCeti.Forcing.BName.exists_subset_countable_le_memVal`: a chain condition on `B` bounds the
  number of possible values.
* `TauCeti.Forcing.BName.exists_subset_lift_mk_le_forall_le_memVal`,
  `TauCeti.Forcing.BName.exists_subset_lift_mk_lt_forall_le_memVal`,
  `TauCeti.Forcing.BName.exists_subset_mk_le_forall_le_memVal`: a single cover of the possible
  values of a family of names.
* `TauCeti.Forcing.CompletionMap.exists_subset_lift_mk_lt_forall_le_exists_le_eqVal`,
  `TauCeti.Forcing.IsCCC.exists_subset_countable_forall_le_exists_le_eqVal`: for a preorder of
  conditions with a chain condition, a name forced below `p` to lie in `x.toBName` has a small set
  of possible values, and the conditions deciding the value to be one of them are dense below `p`.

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

/-- If `b ≤ ⟦τ ∈ y.toBName⟧`, the meets of `b` with the values `⟦τ = z.toBName⟧`, for `z` ranging
over the members of `y`, have join `b`. -/
theorem iSup_inf_eqVal_toBName_eq (h : b ≤ memVal τ y.toBName) :
    ⨆ a, b ⊓ eqVal τ (y.Func a).toBName = b := by
  rw [← inf_iSup_eq, ← memVal_toBName_eq_iSup, inf_eq_left.2 h]

/-- The possible values of a name `τ` below `b` in a pre-set `x`: if `b ≤ ⟦τ ∈ x.toBName⟧`, there
is a sub-pre-set `y ⊆ x` with `b ≤ ⟦τ ∈ y.toBName⟧` whose members `z` have values
`⟦τ = z.toBName⟧` meeting `b` and pairwise disjoint. In particular these values form an antichain of
nonzero elements of `B`, indexed injectively by the members of `y`, and their meets with `b` have
join `b` (`TauCeti.Forcing.BName.iSup_inf_eqVal_toBName_eq`). -/
theorem exists_subset_pairwise_disjoint_eqVal_le_memVal (hb : b ≤ memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ b ≤ memVal τ y.toBName ∧
      (∀ a, ¬Disjoint b (eqVal τ (y.Func a).toBName)) ∧
        Pairwise fun a a' ↦
          Disjoint (eqVal τ (y.Func a).toBName) (eqVal τ (y.Func a').toBName) := by
  set c : x.Type → B := fun a ↦ eqVal τ (x.Func a).toBName
  -- Keep one index in each class of indices with the same value meeting `b`.
  obtain ⟨s, hsS, hs⟩ := Set.exists_subset_bijOn {a | ¬Disjoint b (c a)} c
  refine ⟨⟨s, fun a ↦ x.Func a⟩, fun a ↦ ⟨a.val, PSet.Equiv.refl _⟩, ?_, fun a ↦ hsS a.property,
    fun a a' haa' ↦ ?_⟩
  · calc b = ⨆ a : {a // b ⊓ c a ≠ ⊥}, b ⊓ c a := by
          rw [iSup_ne_bot_subtype, iSup_inf_eqVal_toBName_eq τ hb]
      _ ≤ ⨆ a ∈ {a | ¬Disjoint b (c a)}, b ⊓ c a :=
          iSup_le fun a ↦ le_biSup (b ⊓ c ·) (_root_.disjoint_iff.not.2 a.property)
      _ = ⨆ a ∈ s, b ⊓ c a := ((hs.iSup_comp (b ⊓ ·)).trans iSup_image).symm
      _ ≤ memVal τ (PSet.mk s fun a ↦ x.Func a).toBName := by
          rw [memVal_toBName_eq_iSup]
          exact iSup₂_le fun a ha ↦ le_iSup_of_le ⟨a, ha⟩ inf_le_right
  · refine (eqVal_toBName_eq_or_disjoint τ _ _).resolve_left fun h ↦ haa' (Subtype.ext ?_)
    exact hs.injOn a.property a'.property h

/-- The possible values of a name `τ` below `b` in a pre-set `x` correspond to an antichain of
nonzero elements of `B`: if `b ≤ ⟦τ ∈ x.toBName⟧`, there is a sub-pre-set `y ⊆ x` with
`b ≤ ⟦τ ∈ y.toBName⟧` and an antichain `S` of nonzero elements of `B` with as many elements as `y`
has members. -/
theorem exists_subset_le_memVal_lift_mk_eq (hb : b ≤ memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ b ≤ memVal τ y.toBName ∧
      ∃ S : Set B, ⊥ ∉ S ∧ S.PairwiseDisjoint id ∧ lift.{v} #y.Type = lift.{w} #S := by
  obtain ⟨y, hyx, hby, hne, hd⟩ := exists_subset_pairwise_disjoint_eqVal_le_memVal τ hb
  have hne' (a) : eqVal τ (y.Func a).toBName ≠ ⊥ := fun h ↦ hne a (h ▸ disjoint_bot_right)
  refine ⟨y, hyx, hby, Set.range fun a ↦ eqVal τ (y.Func a).toBName, fun ⟨a, ha⟩ ↦ hne' a ha,
    hd.range_pairwise, ?_⟩
  rw [mk_range_eq_of_injective (pairwise_ne_iff_injective.1 fun a a' h ↦ (hd h).ne (hne' a))]

/-- If every antichain of nonzero elements of `B` has cardinality less than `κ`, a name `τ` has
fewer than `κ` possible values below `b` in a pre-set `x`: if `b ≤ ⟦τ ∈ x.toBName⟧`, there is a
sub-pre-set `y ⊆ x` with fewer than `κ` members such that `b ≤ ⟦τ ∈ y.toBName⟧`. -/
theorem exists_subset_lift_mk_lt_le_memVal {κ : Cardinal.{max v w}}
    (hκ : ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → lift.{w} #S < κ)
    (hb : b ≤ memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{v} #y.Type < κ ∧ b ≤ memVal τ y.toBName := by
  obtain ⟨y, hyx, hby, S, hS, hd, hyS⟩ := exists_subset_le_memVal_lift_mk_eq τ hb
  exact ⟨y, hyx, hyS ▸ hκ S hS hd, hby⟩

/-- If every antichain of nonzero elements of `B` has cardinality at most `μ`, a name `τ` has at
most `μ` possible values below `b` in a pre-set `x`: if `b ≤ ⟦τ ∈ x.toBName⟧`, there is a
sub-pre-set `y ⊆ x` with at most `μ` members such that `b ≤ ⟦τ ∈ y.toBName⟧`. -/
theorem exists_subset_lift_mk_le_le_memVal {μ : Cardinal.{max v w}}
    (hμ : ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → lift.{w} #S ≤ μ)
    (hb : b ≤ memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{v} #y.Type ≤ μ ∧ b ≤ memVal τ y.toBName := by
  obtain ⟨y, hyx, hby, S, hS, hd, hyS⟩ := exists_subset_le_memVal_lift_mk_eq τ hb
  exact ⟨y, hyx, hyS ▸ hμ S hS hd, hby⟩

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

/-- The union `⋃₀ PSet.mk ι y` of a family of sub-pre-sets `y i ⊆ x` is a sub-pre-set of `x`
containing every `y i`, and its members number the sum of the numbers of members of the `y i`. By
the definitions of `PSet.sUnion` and `PSet.mk`, the members of the union are indexed by
`Σ i, (y i).Type`, the member at `⟨i, a⟩` being `(y i).Func a`. -/
private theorem sUnion_mk_subset_lift_mk_eq_sum {ι : Type w} {y : ι → PSet.{w}}
    (hyx : ∀ i, y i ⊆ x) :
    ⋃₀ PSet.mk ι y ⊆ x ∧ (∀ i, y i ⊆ ⋃₀ PSet.mk ι y) ∧
      lift.{v} #(⋃₀ PSet.mk ι y).Type = sum fun i ↦ lift.{v} #(y i).Type := by
  refine ⟨fun ⟨i, a⟩ ↦ hyx i a, fun i a ↦ ⟨⟨i, a⟩, PSet.Equiv.refl _⟩, ?_⟩
  -- `(⋃₀ PSet.mk ι y).Type` is `Σ i, (y i).Type` by definition.
  rw [← lift_sum, ← mk_sigma]
  rfl

/-- If every antichain of nonzero elements of `B` has cardinality at most `μ`, a family `τ` of
names indexed by `ι` has at most `#ι * μ` possible values below `b` in a pre-set `x`: if
`b ≤ ⟦τ i ∈ x.toBName⟧` for every `i`, there is a sub-pre-set `y ⊆ x` with at most `#ι * μ`
members such that `b ≤ ⟦τ i ∈ y.toBName⟧` for every `i`. -/
theorem exists_subset_lift_mk_le_forall_le_memVal {ι : Type w} (τ : ι → BName.{v, w} B)
    {μ : Cardinal.{max v w}}
    (hμ : ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → lift.{w} #S ≤ μ)
    (hb : ∀ i, b ≤ memVal (τ i) x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{v} #y.Type ≤ lift.{v} #ι * μ ∧
      ∀ i, b ≤ memVal (τ i) y.toBName := by
  choose y hyx hy hby using fun i ↦ exists_subset_lift_mk_le_le_memVal (τ i) hμ (hb i)
  obtain ⟨hux, hyu, hcard⟩ := sUnion_mk_subset_lift_mk_eq_sum hyx
  refine ⟨⋃₀ PSet.mk ι y, hux, ?_, fun i ↦ (hby i).trans (memVal_toBName_mono _ (hyu i))⟩
  calc lift.{v} #(⋃₀ PSet.mk ι y).Type = sum fun i ↦ lift.{v} #(y i).Type := hcard
    _ ≤ sum fun _ : ι ↦ μ := sum_le_sum _ _ hy
    _ = lift.{v} #ι * μ := by rw [sum_const, lift_id'.{w, v}, lift_umax.{w, v}]

/-- If `κ` is regular and every antichain of nonzero elements of `B` has cardinality less than
`κ`, a family `τ` of fewer than `κ` names has fewer than `κ` possible values below `b` in a pre-set
`x`: if `b ≤ ⟦τ i ∈ x.toBName⟧` for every `i`, there is a sub-pre-set `y ⊆ x` with fewer than `κ`
members such that `b ≤ ⟦τ i ∈ y.toBName⟧` for every `i`. -/
theorem exists_subset_lift_mk_lt_forall_le_memVal {ι : Type w} (τ : ι → BName.{v, w} B)
    {κ : Cardinal.{max v w}} (hκ : κ.IsRegular) (hι : lift.{v} #ι < κ)
    (hB : ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → lift.{w} #S < κ)
    (hb : ∀ i, b ≤ memVal (τ i) x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{v} #y.Type < κ ∧ ∀ i, b ≤ memVal (τ i) y.toBName := by
  choose y hyx hy hby using fun i ↦ exists_subset_lift_mk_lt_le_memVal (τ i) hB (hb i)
  obtain ⟨hux, hyu, hcard⟩ := sUnion_mk_subset_lift_mk_eq_sum hyx
  exact ⟨⋃₀ PSet.mk ι y, hux, hcard ▸ sum_lt_lift_of_isRegular hκ hι hy,
    fun i ↦ (hby i).trans (memVal_toBName_mono _ (hyu i))⟩

/-- If every antichain of nonzero elements of `B` is countable, a family `τ` of names indexed by
`ι` has at most `#ι * ℵ₀` possible values below `b` in a pre-set `x`: if `b ≤ ⟦τ i ∈ x.toBName⟧`
for every `i`, there is a sub-pre-set `y ⊆ x` with at most `#ι * ℵ₀` members such that
`b ≤ ⟦τ i ∈ y.toBName⟧` for every `i`. -/
theorem exists_subset_mk_le_forall_le_memVal {ι : Type w} (τ : ι → BName.{v, w} B)
    (hB : ∀ S : Set B, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable)
    (hb : ∀ i, b ≤ memVal (τ i) x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ #y.Type ≤ #ι * ℵ₀ ∧ ∀ i, b ≤ memVal (τ i) y.toBName := by
  obtain ⟨y, hyx, hy, hby⟩ := exists_subset_lift_mk_le_forall_le_memVal τ (μ := ℵ₀)
    (fun S hS hd ↦ lift_le_aleph0.2 (le_aleph0_iff_set_countable.2 (hB S hS hd))) hb
  rw [← lift_aleph0.{v, w}, ← lift_mul, lift_le] at hy
  exact ⟨y, hyx, hy, hby⟩

end Frame

end BName

namespace CompletionMap

variable {P : Type u} {B : Type v} [Preorder P] [CompleteBooleanAlgebra B] (e : CompletionMap P B)
  {τ : BName.{v, w} B} {x : PSet.{w}} {p : P}

/-- For a preorder `P` of conditions whose antichains have cardinality less than `κ`, with a
completion map `e` into a complete Boolean algebra, a name `τ` whose membership in the canonical
name of a pre-set `x` lies above `e p` has fewer than `κ` possible values: there is a sub-pre-set
`y ⊆ x` with fewer than `κ` members such that the conditions whose image lies below
`⟦τ = z.toBName⟧` for some member `z` of `y` are dense below `p`. The member `z` may depend on the
condition. -/
theorem exists_subset_lift_mk_lt_forall_le_exists_le_eqVal {κ : Cardinal.{max u v w}}
    (hP : ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → lift.{max v w} #A < κ)
    (hp : e p ≤ BName.memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{max u v} #y.Type < κ ∧
      ∀ q ≤ p, ∃ r ≤ q, ∃ a, e r ≤ BName.eqVal τ (y.Func a).toBName := by
  obtain ⟨y, hyx, hpy, S, hS, hd, hyS⟩ := BName.exists_subset_le_memVal_lift_mk_eq τ hp
  obtain ⟨A, hA, hAS⟩ := e.exists_isAntichain_lift_mk_eq hS hd
  refine ⟨y, hyx, ?_, ?_⟩
  · calc lift.{max u v} #y.Type = lift.{u} (lift.{v} #y.Type) := (lift_lift _).symm
      _ = lift.{w} (lift.{v} #A) := by rw [hyS, hAS, lift_lift, lift_lift]
      _ = lift.{max v w} #A := lift_lift _
      _ < κ := hP A hA
  · rwa [BName.memVal_toBName_eq_iSup, e.apply_le_iSup_iff] at hpy

end CompletionMap

/-- For a ccc preorder `P` of conditions with a completion map `e` into a complete Boolean algebra,
a name `τ` whose membership in the canonical name of a pre-set `x` lies above `e p` has a countable
set of possible values: there is a countable `y ⊆ x` such that the conditions whose image lies below
`⟦τ = z.toBName⟧` for some member `z` of `y` are dense below `p`. The member `z` may depend on the
condition. Countability is external. -/
theorem IsCCC.exists_subset_countable_forall_le_exists_le_eqVal {P : Type u} {B : Type v}
    [Preorder P] [CompleteBooleanAlgebra B] (hP : IsCCC P) (e : CompletionMap P B)
    {τ : BName.{v, w} B} {x : PSet.{w}} {p : P} (hp : e p ≤ BName.memVal τ x.toBName) :
    ∃ y : PSet.{w}, y ⊆ x ∧ Countable y.Type ∧
      ∀ q ≤ p, ∃ r ≤ q, ∃ a, e r ≤ BName.eqVal τ (y.Func a).toBName := by
  obtain ⟨y, hyx, hy, hpy⟩ := BName.exists_subset_countable_le_memVal τ
    (e.forall_isAntichain_countable_iff.1 (isCCC_iff.1 hP)) hp
  exact ⟨y, hyx, hy, by rwa [BName.memVal_toBName_eq_iSup, e.apply_le_iSup_iff] at hpy⟩

end TauCeti.Forcing
