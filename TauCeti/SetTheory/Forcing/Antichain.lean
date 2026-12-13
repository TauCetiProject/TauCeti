/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Antichain
public import Mathlib.Order.Zorn
public import TauCeti.Order.Cofinal
public import TauCeti.Order.PFilter.Generic

/-!
# Maximal antichains of forcing conditions and genericity

Let `P` be a preorder of forcing conditions, smaller conditions being stronger. Two conditions are
*compatible* when they have a common strengthening, `∃ r, r ≤ p ∧ r ≤ q`, and an *antichain* is a
set of pairwise incompatible conditions, that is, an antichain for the compatibility relation in
the sense of Mathlib's `IsAntichain`. A set `A` of conditions is *predense* when every condition is
compatible with a member of `A`, equivalently when the downward closure of `A` is dense
(`TauCeti.isCoinitial_lowerClosure_iff`).

This file proves the combinatorial facts relating antichains, predense sets and dense sets, and
the resulting equivalence between genericity for dense sets and genericity for maximal antichains:

* an antichain is maximal (Mathlib's `IsMaxAntichain` for compatibility) exactly when it is
  predense, so the downward closure of a maximal antichain is a dense lower set;
* every antichain inside a set `S` of conditions extends, by Zorn's lemma, to an antichain inside
  `S` with which every member of `S` is compatible; hence every dense set contains a maximal
  antichain, and every set dense below a condition `p` contains an antichain of conditions below
  `p` which is predense below `p`;
* if each of a family of lower sets `R x` collects the conditions deciding the value `x` of some
  object, and the conditions deciding some value are dense below `p`, then a predense antichain
  below `p` selects, for each of its conditions, a value that condition decides, such that the
  conditions deciding one of the selected values are still dense below `p`; there are at most as
  many selected values as the antichain has conditions (the deciding-antichain argument);
* a filter meets an antichain in at most one condition, so a filter generic for an antichain meets
  it in exactly one;
* a filter meets every dense set exactly when it meets every maximal antichain, and exactly when
  it meets every dense lower set, by the transport of genericity
  `Order.PFilter.isGeneric_iff_of_forall_exists_subset_lowerClosure`.

Predense sets need not be dense: on the natural numbers with their usual order every condition is
compatible with `1`, but `{1}` is not dense. So genericity for dense tests reaches a maximal
antichain through its downward closure, which is dense, rather than through the antichain itself.

## Main declarations

* `TauCeti.Forcing.isMaxAntichain_iff`: the maximal antichains are the predense antichains.
* `IsMaxAntichain.isCoinitial_lowerClosure`: the downward closure of a maximal antichain is dense.
* `TauCeti.Forcing.exists_superset_isAntichain_forall_compatible`: maximal antichain refinements
  inside a set of conditions, extending a given antichain.
* `TauCeti.Forcing.exists_isMaxAntichain_subset`: every dense set contains a maximal antichain.
* `TauCeti.Forcing.exists_isAntichain_subset_inter_Iic`: every set dense below a condition `p`
  contains an antichain of conditions below `p` which is predense below `p`.
* `TauCeti.Forcing.exists_isAntichain_forall_mem_forall_le_exists_le_mem`: a deciding antichain
  below a condition, with the values it decides.
* `Order.PFilter.inter_subsingleton_of_isAntichain`, `Order.PFilter.IsGeneric.existsUnique_mem`:
  a filter meets an antichain at most once, and a generic one exactly once.
* `Order.PFilter.isGeneric_setOf_isMaxAntichain_iff_isCoinitial`,
  `Order.PFilter.isGeneric_setOf_isMaxAntichain_iff_isCoinitial_and_isLowerSet`: meeting every
  maximal antichain, every dense set and every dense lower set are equivalent.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §2 (antichains, predense sets and the equivalent forms of genericity).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

open Set

variable {P : Type*} [Preorder P] {A D : Set P} {p : P}

namespace TauCeti.Forcing

/-! ### Maximal antichains and refinements -/

/-- **Maximal antichain refinements.** Every antichain `A₀` of conditions inside a set `S` of
conditions extends to an antichain `A` inside `S` with which every member of `S` is compatible; in
other words, `A` is maximal among the antichains inside `S`. -/
theorem exists_superset_isAntichain_forall_compatible {A₀ S : Set P}
    (hA₀ : IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A₀) (hA₀S : A₀ ⊆ S) :
    ∃ A, A₀ ⊆ A ∧ A ⊆ S ∧ IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧
      ∀ q ∈ S, ∃ a ∈ A, ∃ r, r ≤ q ∧ r ≤ a := by
  obtain ⟨A, hA₀A, hA⟩ := zorn_subset_nonempty
    {A : Set P | A ⊆ S ∧ IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A}
    -- An antichain is a `Set.Pairwise` family, so the union of a chain of antichains is one.
    (fun c hc hchain _ ↦ ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hc hs).1,
      (pairwise_sUnion hchain.directedOn).2 fun s hs ↦ (hc hs).2⟩,
      fun _ hs ↦ subset_sUnion_of_mem hs⟩) A₀ ⟨hA₀S, hA₀⟩
  refine ⟨A, hA₀A, hA.prop.1, hA.prop.2, fun q hq ↦ ?_⟩
  -- Otherwise `q` is incompatible with every member of `A`, so it could be added to `A`; by
  -- maximality it is a member, but it is compatible with itself.
  by_contra! h
  have hins : insert q A ∈ {A : Set P | A ⊆ S ∧ IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A} :=
    ⟨insert_subset hq hA.prop.1, hA.prop.2.insert (fun b hb _ ⟨r, hrb, hrq⟩ ↦ h b hb r hrq hrb)
      fun b hb _ ⟨r, hrq, hrb⟩ ↦ h b hb r hrq hrb⟩
  have hqA : q ∈ A := hA.eq_of_subset hins (subset_insert q A) ▸ mem_insert q A
  exact h q hqA q le_rfl le_rfl

/-- **Maximal antichains are the predense antichains.** An antichain of pairwise incompatible
conditions is maximal exactly when every condition is compatible with one of its members. -/
theorem isMaxAntichain_iff :
    IsMaxAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ↔
      IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧ ∀ q, ∃ a ∈ A, ∃ r, r ≤ q ∧ r ≤ a := by
  refine ⟨fun h ↦ ⟨h.isAntichain, fun q ↦ ?_⟩, fun ⟨hA, hd⟩ ↦ ⟨hA, fun t ht hAt ↦ ?_⟩⟩
  · obtain ⟨A', hAA', -, hA', hd⟩ :=
      exists_superset_isAntichain_forall_compatible h.isAntichain (subset_univ A)
    rw [h.maximal_isAntichain.eq_of_subset hA' hAA']
    exact hd q (mem_univ q)
  · refine hAt.antisymm fun x hx ↦ ?_
    obtain ⟨a, ha, r, hrx, hra⟩ := hd x
    exact ht.eq hx (hAt ha) ⟨r, hrx, hra⟩ ▸ ha

/-- Every set `D` of conditions such that each condition of `s` lies above a member of `D` contains
an antichain of conditions below members of `s`, such that every condition of `s` is compatible
with a member of the antichain. -/
theorem exists_isAntichain_subset_inter_lowerClosure {s : Set P} (hD : IsCoinitialFor s D) :
    ∃ A ⊆ D ∩ lowerClosure s, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧
      ∀ q ∈ s, ∃ a ∈ A, ∃ r, r ≤ q ∧ r ≤ a := by
  obtain ⟨A, -, hAD, hA, hcompat⟩ := exists_superset_isAntichain_forall_compatible
    IsAntichain.empty (empty_subset (D ∩ lowerClosure s))
  refine ⟨A, hAD, hA, fun q hq ↦ ?_⟩
  obtain ⟨d, hd, hdq⟩ := hD hq
  obtain ⟨a, ha, r, hrd, hra⟩ := hcompat d ⟨hd, q, hq, hdq⟩
  exact ⟨a, ha, r, hrd.trans hdq, hra⟩

/-- **Maximal antichain refinement of a dense set.** Every dense set of conditions contains a
maximal antichain. -/
theorem exists_isMaxAntichain_subset (hD : IsCoinitial D) :
    ∃ A ⊆ D, IsMaxAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A := by
  obtain ⟨A, hAD, hA, hcompat⟩ :=
    exists_isAntichain_subset_inter_lowerClosure (s := univ) fun q _ ↦ hD q
  exact ⟨A, hAD.trans inter_subset_left,
    isMaxAntichain_iff.2 ⟨hA, fun q ↦ hcompat q (mem_univ q)⟩⟩

/-- **Antichain refinement below a condition.** Every set of conditions dense below the condition
`p` contains an antichain of conditions below `p` which is predense below `p`: every strengthening
of `p` is compatible with one of its members. -/
theorem exists_isAntichain_subset_inter_Iic (hD : IsCoinitialFor (Iic p) D) :
    ∃ A ⊆ D ∩ Iic p, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧
      ∀ q ≤ p, ∃ a ∈ A, ∃ r, r ≤ q ∧ r ≤ a := by
  obtain ⟨A, hAD, hA, hcompat⟩ := exists_isAntichain_subset_inter_lowerClosure hD
  refine ⟨A, fun a ha ↦ ⟨(hAD ha).1, ?_⟩, hA, fun q hq ↦ hcompat q hq⟩
  obtain ⟨q, hq, haq⟩ := (hAD ha).2
  exact haq.trans hq

/-- **Deciding antichain.** Let `R x`, for `x : X`, be a lower set of conditions, read as the
conditions deciding the value `x` of some object. If the conditions deciding some value are dense
below the condition `p`, there is an antichain `A` of conditions below `p`, predense below `p`, and
an assignment `g` of a value to each condition of `A` that decides it, such that the conditions
deciding one of the values `g a` are dense below `p`. The sets `R x` may overlap, so this is a
dense selection of values rather than a list of every value decided below `p`; the selected values
`g a` are at most as many as the antichain has conditions. -/
theorem exists_isAntichain_forall_mem_forall_le_exists_le_mem {X : Type*} {R : X → Set P}
    (hR : ∀ x, IsLowerSet (R x)) (hp : ∀ r ≤ p, ∃ q ≤ r, ∃ x, q ∈ R x) :
    ∃ A ⊆ Iic p, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧
      (∀ q ≤ p, ∃ a ∈ A, ∃ r, r ≤ q ∧ r ≤ a) ∧
      ∃ g : A → X, (∀ a, (a : P) ∈ R (g a)) ∧ ∀ r ≤ p, ∃ q ≤ r, ∃ a, q ∈ R (g a) := by
  obtain ⟨A, hAD, hA, hcompat⟩ := exists_isAntichain_subset_inter_Iic (D := {q | ∃ x, q ∈ R x})
    fun r hr ↦ by obtain ⟨q, hqr, hq⟩ := hp r hr; exact ⟨q, hq, hqr⟩
  choose g hg using fun a : A ↦ (hAD a.property).1
  refine ⟨A, fun a ha ↦ (hAD ha).2, hA, hcompat, g, hg, fun r hr ↦ ?_⟩
  obtain ⟨a, ha, s, hsr, hsa⟩ := hcompat r hr
  exact ⟨s, hsr, ⟨a, ha⟩, hR _ hsa (hg ⟨a, ha⟩)⟩

end TauCeti.Forcing

/-- The downward closure of a maximal antichain of conditions is dense. -/
theorem IsMaxAntichain.isCoinitial_lowerClosure
    (h : IsMaxAntichain (fun p q : P ↦ ∃ r, r ≤ p ∧ r ≤ q) A) :
    IsCoinitial (lowerClosure A : Set P) :=
  TauCeti.isCoinitial_lowerClosure_iff.2 (TauCeti.Forcing.isMaxAntichain_iff.1 h).2

namespace Order.PFilter

variable {G : PFilter P} {𝒟 : Set (Set P)}

/-! ### Filters meeting antichains -/

/-- A filter of conditions meets an antichain in at most one condition, since any two members of a
filter are compatible. -/
theorem inter_subsingleton_of_isAntichain (G : PFilter P)
    (hA : IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A) : ((G : Set P) ∩ A).Subsingleton :=
  inter_subsingleton_of_isChain_of_isAntichain
    (fun p hp q hq _ ↦ .inl <| (G.directed p hp q hq).imp fun _ h ↦ h.2) hA

/-- A filter generic for a family of tests meets each antichain among the tests in exactly one
condition. -/
theorem IsGeneric.existsUnique_mem (hG : G.IsGeneric 𝒟) (hA𝒟 : A ∈ 𝒟)
    (hA : IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A) : ∃! a, a ∈ G ∧ a ∈ A :=
  let ⟨a, ha⟩ := hG.exists_mem hA𝒟
  ⟨a, ha, fun _ hb ↦ G.inter_subsingleton_of_isAntichain hA hb ha⟩

/-! ### Dense tests and antichain tests -/

/-- **Genericity through maximal antichains.** A filter of conditions meets every maximal antichain
exactly when it meets every dense set. -/
theorem isGeneric_setOf_isMaxAntichain_iff_isCoinitial :
    G.IsGeneric {A | IsMaxAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A} ↔
      G.IsGeneric {D | IsCoinitial D} :=
  isGeneric_iff_of_forall_exists_subset_lowerClosure
    (fun _ hA ↦ ⟨_, hA.isCoinitial_lowerClosure, subset_rfl⟩)
    fun _ hD ↦ (TauCeti.Forcing.exists_isMaxAntichain_subset hD).imp fun _ h ↦
      ⟨h.2, h.1.trans subset_lowerClosure⟩

/-- A filter of conditions meets every maximal antichain exactly when it meets every dense lower
set. -/
theorem isGeneric_setOf_isMaxAntichain_iff_isCoinitial_and_isLowerSet :
    G.IsGeneric {A | IsMaxAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A} ↔
      G.IsGeneric {D | IsCoinitial D ∧ IsLowerSet D} :=
  isGeneric_iff_of_forall_exists_subset_lowerClosure
    (fun _ hA ↦ ⟨_, ⟨hA.isCoinitial_lowerClosure, (lowerClosure _).lower⟩, subset_rfl⟩)
    fun _ hD ↦ (TauCeti.Forcing.exists_isMaxAntichain_subset hD.1).imp fun _ h ↦
      ⟨h.2, h.1.trans subset_lowerClosure⟩

end Order.PFilter
