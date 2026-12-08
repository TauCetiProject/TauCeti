/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.Preorder.PairwiseChain
import Mathlib.Order.Zorn
import TauCeti.SetTheory.Cardinal.AlephOne
import TauCeti.SetTheory.Cardinal.Arithmetic
import TauCeti.SetTheory.Cardinal.Partition.Pigeonhole

/-!
# The Δ-system lemma

A family of sets `f i` indexed by a set `s` is a *Δ-system with root `r`* if any two of its
members with distinct indices intersect exactly in `r`. The *Δ-system lemma* says that a family of
finite sets indexed by a set of regular uncountable cardinality `κ` has a Δ-subsystem with `κ`
indices; in particular every uncountable family of finite sets has an uncountable Δ-subsystem.

The proof is by induction on the common size `n` of the sets, which may be assumed after a first
application of the pigeonhole principle. If some point lies in `κ` of the sets, remove it from
them and apply the induction hypothesis, putting the point back into the root. Otherwise every
point lies in fewer than `κ` of the sets, and a maximal pairwise disjoint subfamily has `κ`
indices: a smaller one would meet fewer than `κ` of the sets, and any other set could be added to
it. Only the first pigeonhole step uses the uncountability of `κ`: for sets of a fixed size `n`,
the lemma also holds for `κ = ℵ₀`.

A further application of the pigeonhole principle, at each point of the finite root, thins a
Δ-system so that given functions `g i`, whose values at each point range over fewer than `κ`
elements, agree on the root. Then any two of them agree on the common points of their domains.
This is the combinatorial core of the proof that finite partial functions with countable values,
ordered by extension, have the Knaster property: among uncountably many of them, uncountably many
are pairwise compatible.

## Main declarations

* `TauCeti.IsDeltaSystem`: a family of sets is a Δ-system with a given root on a set of indices.
* `TauCeti.exists_pairwiseDisjoint_of_forall_mk_lt`: a family of finite sets indexed by a set of
  regular cardinality `κ`, each point lying in fewer than `κ` of them, has a pairwise disjoint
  subfamily with `κ` indices.
* `TauCeti.exists_isDeltaSystem_of_encard_eq`: the Δ-system lemma for sets of a fixed finite size
  and any regular cardinal.
* `TauCeti.exists_isDeltaSystem`: the Δ-system lemma for a regular uncountable cardinal.
* `TauCeti.exists_isDeltaSystem_of_not_countable`: the Δ-system lemma for uncountable families.
* `TauCeti.exists_isDeltaSystem_forall_apply_eq` and
  `TauCeti.exists_isDeltaSystem_forall_apply_eq_of_not_countable`: a Δ-system along which given
  functions agree on the root, when their values at each point range over fewer than `κ`
  elements, respectively over countably many.
* `TauCeti.IsDeltaSystem.apply_eq_apply_of_mem_inter`: functions agreeing on the root of a
  Δ-system agree on the common points of any two members.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics 102, North-Holland (1980), Chapter II, Theorem 1.5 (the Δ-system
  lemma) and Chapter VII, Lemma 5.4 (the countable chain condition of Cohen forcing).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Theorem 9.18.
-/

public section

universe u v w

open Cardinal Set

namespace TauCeti

variable {ι : Type u} {α : Type v}

/-! ### Δ-systems -/

/-- The family of sets `f` is a *Δ-system with root `r`* on the set of indices `s`: any two
members `f i` and `f j` with distinct indices `i, j ∈ s` intersect exactly in `r`. -/
def IsDeltaSystem (f : ι → Set α) (s : Set ι) (r : Set α) : Prop :=
  s.Pairwise fun i j ↦ f i ∩ f j = r

variable {f g : ι → Set α} {s t : Set ι} {r : Set α} {i j : ι}

/-- Unfolding `TauCeti.IsDeltaSystem`. -/
theorem isDeltaSystem_iff :
    IsDeltaSystem f s r ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ∩ f j = r :=
  Iff.rfl

/-- Two members of a Δ-system with distinct indices intersect in the root. -/
theorem IsDeltaSystem.inter_eq (h : IsDeltaSystem f s r) (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) : f i ∩ f j = r :=
  h hi hj hij

/-- The root of a Δ-system is contained in every member, as soon as there are two indices. -/
theorem IsDeltaSystem.subset (h : IsDeltaSystem f s r) (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) : r ⊆ f i :=
  h.inter_eq hi hj hij ▸ inter_subset_left

/-- A Δ-system restricts to any smaller set of indices. -/
theorem IsDeltaSystem.mono (h : IsDeltaSystem f s r) (hts : t ⊆ s) : IsDeltaSystem f t r :=
  Set.Pairwise.mono hts h

/-- Being a Δ-system only depends on the members indexed by the given set of indices. -/
theorem IsDeltaSystem.congr (h : IsDeltaSystem f s r) (hfg : EqOn f g s) :
    IsDeltaSystem g s r := isDeltaSystem_iff.2 fun i hi j hj hij ↦ by
  rw [← hfg hi, ← hfg hj, h.inter_eq hi hj hij]

/-- A family indexed by at most one index is a Δ-system with any root. -/
theorem _root_.Set.Subsingleton.isDeltaSystem (hs : s.Subsingleton) (f : ι → Set α) (r : Set α) :
    IsDeltaSystem f s r :=
  hs.pairwise _

/-- A Δ-system with empty root is a pairwise disjoint family. -/
@[simp]
theorem isDeltaSystem_empty_iff : IsDeltaSystem f s ∅ ↔ s.PairwiseDisjoint f :=
  ⟨Set.Pairwise.mono' fun _ _ ↦ disjoint_iff_inter_eq_empty.2,
    Set.Pairwise.mono' fun _ _ ↦ disjoint_iff_inter_eq_empty.1⟩

/-- Adding a point to every member of a Δ-system gives a Δ-system, the point being added to the
root. -/
theorem IsDeltaSystem.insert (h : IsDeltaSystem f s r) (a : α) :
    IsDeltaSystem (fun i ↦ insert a (f i)) s (insert a r) := isDeltaSystem_iff.2
  fun i hi j hj hij ↦ by rw [← insert_inter_distrib, h.inter_eq hi hj hij]

/-- Functions agreeing on the root of a Δ-system agree on the common points of any two members. -/
theorem IsDeltaSystem.apply_eq_apply_of_mem_inter {β : α → Type w} {g : ι → ∀ a, β a}
    (h : IsDeltaSystem f s r) (hg : ∀ i ∈ s, ∀ j ∈ s, ∀ a ∈ r, g i a = g j a) (hi : i ∈ s)
    (hj : j ∈ s) {a : α} (ha : a ∈ f i ∩ f j) : g i a = g j a := by
  obtain rfl | hij := eq_or_ne i j
  · rfl
  · exact hg i hi j hj a (h.inter_eq hi hj hij ▸ ha)

/-! ### The Δ-system lemma -/

variable {κ : Cardinal.{u}} {A : Set ι}

/-- A family of finite sets indexed by a set `A` of cardinality at least a regular cardinal `κ`,
each point lying in fewer than `κ` of them, is pairwise disjoint on some `B ⊆ A` of cardinality
`κ`. -/
theorem exists_pairwiseDisjoint_of_forall_mk_lt (hκ : κ.IsRegular) (hf : ∀ i ∈ A, (f i).Finite)
    (hA : κ ≤ #A) (h : ∀ x, #{i ∈ A | x ∈ f i} < κ) :
    ∃ B ⊆ A, #B = κ ∧ B.PairwiseDisjoint f := by
  -- Take a maximal pairwise disjoint subfamily `S`.
  obtain ⟨S, hS⟩ := zorn_subset {S | S ⊆ A ∧ S.PairwiseDisjoint f} fun c hcS hc ↦
    ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hcS hs).1, (hc.pairwiseDisjoint_sUnion f).2 fun s hs ↦
      (hcS hs).2⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
  suffices hSκ : κ ≤ #S by
    obtain ⟨B, hBS, hB⟩ := le_mk_iff_exists_subset.1 hSκ
    exact ⟨B, hBS.trans hS.prop.1, hB, hS.prop.2.subset hBS⟩
  refine not_lt.1 fun hSκ ↦ ?_
  -- If `S` had fewer than `κ` indices, fewer than `κ` members of the family would meet a member
  -- of `S`, so some index `j ∉ S` would give a member disjoint from every member of `S`.
  set N := ⋃ i ∈ S, ⋃ x ∈ f i, {j ∈ A | x ∈ f j}
  have hN : #N < κ := (card_biUnion_lt_iff_forall_of_isRegular hκ hSκ).2 fun i hi ↦
    (hf i (hS.prop.1 hi)).mk_biUnion_lt hκ.aleph0_le fun x _ ↦ h x
  obtain ⟨j, hjA, hj⟩ : ∃ j ∈ A, j ∉ S ∪ N := not_subset.1 fun hsub ↦
    (hA.trans (mk_le_mk_of_subset hsub)).not_gt
      ((mk_union_le S N).trans_lt (add_lt_of_lt hκ.aleph0_le hSκ hN))
  rw [mem_union, not_or] at hj
  refine hj.1 (hS.2 ⟨insert_subset hjA hS.prop.1, hS.prop.2.insert fun i hi _ ↦ ?_⟩
    (subset_insert j S) (mem_insert j S))
  exact disjoint_left.2 fun x hxj hxi ↦ hj.2 (mem_biUnion hi (mem_biUnion hxi ⟨hjA, hxj⟩))

/-- **The Δ-system lemma for sets of a fixed size.** If `κ` is a regular cardinal, every family
of sets with `n` elements each, indexed by a set `A` of cardinality at least `κ`, is a Δ-system on
some `B ⊆ A` of cardinality `κ`. Here `κ` may be `ℵ₀`. -/
theorem exists_isDeltaSystem_of_encard_eq (hκ : κ.IsRegular) :
    ∀ {n : ℕ} {A : Set ι} {f : ι → Set α}, (∀ i ∈ A, (f i).encard = n) → κ ≤ #A →
      ∃ B ⊆ A, #B = κ ∧ ∃ r, IsDeltaSystem f B r
  | 0, A, f, hf, hA => by
    -- All the sets are empty.
    obtain ⟨B, hBA, hB⟩ := le_mk_iff_exists_subset.1 hA
    refine ⟨B, hBA, hB, ∅, isDeltaSystem_iff.2 fun i hi j _ _ ↦ ?_⟩
    rw [encard_eq_zero.1 (hf i (hBA hi)), empty_inter]
  | n + 1, A, f, hf, hA => by
    by_cases hx : ∃ x, κ ≤ #{i ∈ A | x ∈ f i}
    · -- Some point `x` lies in at least `κ` of the sets: remove it, and put it back in the root.
      obtain ⟨x, hx⟩ := hx
      obtain ⟨B, hBA, hB, r, hr⟩ := exists_isDeltaSystem_of_encard_eq hκ (n := n)
        (f := fun i ↦ f i \ {x}) (fun i (hi : i ∈ {i ∈ A | x ∈ f i}) ↦ by
          rw [encard_sdiff_singleton_of_mem hi.2, hf i hi.1]
          norm_cast) hx
      exact ⟨B, hBA.trans (sep_subset A _), hB, insert x r, (hr.insert x).congr fun i hi ↦
        insert_sdiff_singleton.trans (insert_eq_of_mem (hBA hi).2)⟩
    · -- Every point lies in fewer than `κ` of the sets: take a pairwise disjoint subfamily.
      push Not at hx
      obtain ⟨B, hBA, hB, hd⟩ := exists_pairwiseDisjoint_of_forall_mk_lt hκ
        (fun i hi ↦ finite_of_encard_eq_coe (hf i hi)) hA hx
      exact ⟨B, hBA, hB, ∅, isDeltaSystem_empty_iff.2 hd⟩

/-- **The Δ-system lemma.** If `κ` is a regular uncountable cardinal, every family of finite sets
indexed by a set `A` of cardinality at least `κ` is a Δ-system on some `B ⊆ A` of cardinality
`κ`. -/
theorem exists_isDeltaSystem (hκ : κ.IsRegular) (hκ₀ : ℵ₀ < κ) (hf : ∀ i ∈ A, (f i).Finite)
    (hA : κ ≤ #A) : ∃ B ⊆ A, #B = κ ∧ ∃ r, IsDeltaSystem f B r := by
  -- Some size `n` is shared by at least `κ` of the sets.
  obtain ⟨n, hn⟩ := infinite_pigeonhole_set_lift (fun i ↦ (f i).ncard) κ hA hκ.aleph0_le
    (by simpa [hκ.cof_ord] using hκ₀)
  obtain ⟨B, hBA, hB, hr⟩ := exists_isDeltaSystem_of_encard_eq hκ
    (fun i (hi : i ∈ A ∩ _) ↦ (hf i hi.1).cast_ncard_eq.symm.trans (congrArg _ hi.2)) hn
  exact ⟨B, hBA.trans inter_subset_left, hB, hr⟩

/-- **The Δ-system lemma for uncountable families.** Every family of finite sets indexed by an
uncountable set `A` is a Δ-system on some uncountable `B ⊆ A`. -/
theorem exists_isDeltaSystem_of_not_countable (hf : ∀ i ∈ A, (f i).Finite) (hA : ¬A.Countable) :
    ∃ B ⊆ A, ¬B.Countable ∧ ∃ r, IsDeltaSystem f B r := by
  obtain ⟨B, hBA, hB, hr⟩ :=
    exists_isDeltaSystem isRegular_aleph_one aleph0_lt_aleph_one hf (aleph_one_le_mk_iff.2 hA)
  exact ⟨B, hBA, aleph_one_le_mk_iff.1 hB.ge, hr⟩

/-- **The Δ-system lemma with agreement on the root.** Let `κ` be a regular uncountable cardinal,
`f i` finite sets indexed by a set `A` of cardinality at least `κ`, and `g i` functions whose
values at each point `a` range over a type of cardinality less than `κ`. Then `f` is a Δ-system
on some `B ⊆ A` of cardinality `κ` with a root `r` on which the functions `g i` for `i ∈ B` all
agree. -/
theorem exists_isDeltaSystem_forall_apply_eq {β : α → Type w} (hκ : κ.IsRegular) (hκ₀ : ℵ₀ < κ)
    (hf : ∀ i ∈ A, (f i).Finite) (g : ι → ∀ a, β a) (hβ : ∀ a, lift.{u} #(β a) < lift.{w} κ)
    (hA : κ ≤ #A) :
    ∃ B ⊆ A, #B = κ ∧ ∃ r, IsDeltaSystem f B r ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ a ∈ r, g i a = g j a := by
  obtain ⟨B, hBA, hB, r, hr⟩ := exists_isDeltaSystem hκ hκ₀ hf hA
  -- The root is finite, as the intersection of two of the sets.
  obtain ⟨i, hi, j, hj, hij⟩ : B.Nontrivial := not_subsingleton_iff.1 fun hs ↦
    (one_lt_aleph0.trans hκ₀).not_ge (hB ▸ mk_le_one_iff_set_subsingleton.2 hs)
  obtain ⟨C, hCB, hC, hCg⟩ := exists_subset_le_mk_forall_apply_eq g
    ((hf i (hBA hi)).subset (hr.subset hi hj hij)) κ hB.ge hκ.aleph0_le
    fun a _ ↦ by rw [hκ.cof_ord]; exact hβ a
  obtain ⟨D, hDC, hD⟩ := le_mk_iff_exists_subset.1 hC
  exact ⟨D, hDC.trans (hCB.trans hBA), hD, r, hr.mono (hDC.trans hCB),
    fun i hi j hj ↦ hCg i (hDC hi) j (hDC hj)⟩

/-- **The Δ-system lemma for uncountable families, with agreement on the root.** If `f i` are
finite sets indexed by an uncountable set `A` and `g i` are functions with countable values, then
`f` is a Δ-system on some uncountable `B ⊆ A` with a root `r` on which the functions `g i` for
`i ∈ B` all agree. -/
theorem exists_isDeltaSystem_forall_apply_eq_of_not_countable {β : α → Type w}
    [∀ a, Countable (β a)] (hf : ∀ i ∈ A, (f i).Finite) (g : ι → ∀ a, β a) (hA : ¬A.Countable) :
    ∃ B ⊆ A, ¬B.Countable ∧ ∃ r, IsDeltaSystem f B r ∧
      ∀ i ∈ B, ∀ j ∈ B, ∀ a ∈ r, g i a = g j a := by
  obtain ⟨B, hBA, hB, hr⟩ := exists_isDeltaSystem_forall_apply_eq isRegular_aleph_one
    aleph0_lt_aleph_one hf g
    (fun _ ↦ (lift_le_aleph0.2 mk_le_aleph0).trans_lt (aleph0_lt_lift.2 aleph0_lt_aleph_one))
    (aleph_one_le_mk_iff.2 hA)
  exact ⟨B, hBA, aleph_one_le_mk_iff.1 hB.ge, hr⟩

end TauCeti
