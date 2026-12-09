/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Small.Basic
public import TauCeti.SetTheory.Forcing.PName

/-!
# Names for the empty set, pairs and unions

The axioms of Empty Set, Pairing and Union hold in a generic extension because each of these sets
has an explicit name, built from names for its ingredients, whose valuation is the intended set.
This file constructs those names over a type `P` of forcing conditions and computes their
valuations at a set `G` of conditions, under the weakest hypotheses on `G` that each computation
uses:

* the empty name `∅`, with no children, whose valuation at every set of conditions is empty;
* the name `insert σ τ`, which adds `σ` under the weakest condition `⊤` to the children of `τ`.
  At a set of conditions containing `⊤` its valuation is that of `τ` with the valuation of `σ`
  inserted. The singleton name `{σ}` is `insert σ ∅`, and the unordered pair name `{σ, τ}` is
  `insert σ {τ}`, whose valuation is the pair of the valuations of `σ` and `τ`;
* the union name `τ.sUnion`, whose children are the children `ρ` of the children `π` of `τ`, each
  repeated once for every condition `r` that strengthens both the condition of `π` in `τ` and that
  of `ρ` in `π`, the copy carrying `r`. At an upward closed, downward directed set of conditions,
  such as a filter, its valuation is the union of the valuation of `τ`.

The conditions `r` of the union name are reindexed in the universe `w` of child indices, which
requires `Small.{w} P` rather than `P : Type w`. This allows, for instance, conditions that are the
members of a set in the universe `w`, whose type lives in a larger universe.

These constructions extend those of pre-sets: the canonical names of `∅`, `insert x y` and `{x}`
are the empty name, the name `insert` of the canonical names of `x` and `y`, and the singleton
name of the canonical name of `x` (`PSet.toPName_empty`, `PSet.toPName_insert`,
`PSet.toPName_singleton`). An inductive set needs no new construction: the canonical name of the
von Neumann ordinal `ω` has valuation equivalent to `ω` at every set of conditions containing `⊤`
(`PSet.toPName_val_equiv`).

## Main declarations

* `TauCeti.Forcing.PName.val_empty_equiv`: the valuation of the empty name.
* `TauCeti.Forcing.PName.mem_val_insert_iff`, `TauCeti.Forcing.PName.val_insert_equiv`: the
  valuation of `insert σ τ`, and likewise `val_singleton_equiv` and `val_pair_equiv`.
* `TauCeti.Forcing.PName.sUnion`, `TauCeti.Forcing.PName.mem_val_sUnion_iff`: the union name and
  the members of its valuation at an arbitrary set of conditions.
* `TauCeti.Forcing.PName.val_sUnion_equiv`: at an upward closed, downward directed set of
  conditions, the valuation of the union name is the union of the valuation.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII (the names `up(σ, τ)` of unordered pairs, and the verification of Pairing and Union
  in a generic extension).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the proof that
  a generic extension satisfies Pairing and Union).
-/

public section

universe u w

namespace TauCeti.Forcing.PName

variable {P : Type u} {ρ σ τ : PName.{u, w} P} {G : Set P} {z : PSet.{w}}

/-! ### The empty name -/

/-- The empty name, with no children. Its valuation at every set of conditions is empty
(`TauCeti.Forcing.PName.val_empty_equiv`). -/
instance : EmptyCollection (PName.{u, w} P) :=
  ⟨mk PEmpty PEmpty.elim PEmpty.elim⟩

theorem empty_def : (∅ : PName.{u, w} P) = mk PEmpty PEmpty.elim PEmpty.elim :=
  (rfl)

/-- The empty name has no child indices. -/
instance : IsEmpty (∅ : PName.{u, w} P).Index := by
  rw [empty_def, index_mk]
  infer_instance

/-- The empty name has no children. -/
@[simp]
theorem not_isChild_empty : ¬IsChild ρ (∅ : PName.{u, w} P) := by
  rw [empty_def, isChild_mk_iff]
  exact fun ⟨i, _⟩ ↦ i.elim

/-- No pre-set belongs to the valuation of the empty name. -/
@[simp]
theorem notMem_val_empty : z ∉ (∅ : PName.{u, w} P).val G :=
  fun hz ↦ let ⟨i, _⟩ := mem_val_iff.1 hz; isEmptyElim i

/-- The valuation of the empty name at any set of conditions is equivalent to the empty pre-set. -/
@[simp]
theorem val_empty_equiv (G : Set P) : ((∅ : PName.{u, w} P).val G).Equiv (∅ : PSet.{w}) :=
  PSet.equiv_iff_mem.2 <| iff_of_false notMem_val_empty (PSet.notMem_empty _)

/-! ### Insertion, singletons and unordered pairs -/

section Insert

variable [Top P]

/-- The name `insert σ τ`: the children of `τ` with their conditions, together with the child `σ`
under the weakest condition `⊤`. At a set of conditions containing `⊤`, its valuation is that of
`τ` with the valuation of `σ` inserted (`TauCeti.Forcing.PName.val_insert_equiv`). -/
instance : Insert (PName.{u, w} P) (PName.{u, w} P) :=
  ⟨fun σ τ ↦ mk (Option τ.Index) (fun o ↦ o.elim σ τ.child) fun o ↦ o.elim ⊤ τ.cond⟩

theorem insert_def (σ τ : PName.{u, w} P) :
    insert σ τ = mk (Option τ.Index) (fun o ↦ o.elim σ τ.child) fun o ↦ o.elim ⊤ τ.cond :=
  (rfl)

/-- The singleton name `{σ}` is `insert σ ∅`: its only child is `σ`, under the condition `⊤`. -/
instance : Singleton (PName.{u, w} P) (PName.{u, w} P) :=
  ⟨fun σ ↦ insert σ ∅⟩

instance : LawfulSingleton (PName.{u, w} P) (PName.{u, w} P) :=
  ⟨fun _ ↦ rfl⟩

/-- The children of `insert σ τ` are `σ` and the children of `τ`. -/
@[simp]
theorem isChild_insert_iff : IsChild ρ (insert σ τ) ↔ ρ = σ ∨ IsChild ρ τ := by
  rw [insert_def, isChild_mk_iff, isChild_iff]
  simp [Option.exists, eq_comm]

/-- The only child of `{σ}` is `σ`. -/
@[simp]
theorem isChild_singleton_iff : IsChild ρ ({σ} : PName.{u, w} P) ↔ ρ = σ := by
  simp [← insert_empty_eq]

/-- A pre-set belongs to the valuation of `insert σ τ` at a set of conditions containing `⊤`
exactly when it is equivalent to the valuation of `σ` or belongs to the valuation of `τ`. -/
@[simp]
theorem mem_val_insert_iff (hG : ⊤ ∈ G) :
    z ∈ (insert σ τ).val G ↔ z.Equiv (σ.val G) ∨ z ∈ τ.val G := by
  rw [insert_def, mem_val_iff, mem_val_iff]
  constructor
  · rintro ⟨_ | i, hi, hz⟩
    · exact Or.inl hz
    · exact Or.inr ⟨i, hi, hz⟩
  · rintro (hz | ⟨i, hi, hz⟩)
    · exact ⟨none, hG, hz⟩
    · exact ⟨some i, hi, hz⟩

/-- At a set of conditions containing `⊤`, the valuation of `insert σ τ` is equivalent to the
valuation of `τ` with the valuation of `σ` inserted. -/
theorem val_insert_equiv (hG : ⊤ ∈ G) :
    ((insert σ τ).val G).Equiv (insert (σ.val G) (τ.val G)) :=
  PSet.equiv_iff_mem.2 <| by simp [mem_val_insert_iff hG]

/-- A pre-set belongs to the valuation of `{σ}` at a set of conditions containing `⊤` exactly when
it is equivalent to the valuation of `σ`. -/
@[simp]
theorem mem_val_singleton_iff (hG : ⊤ ∈ G) :
    z ∈ ({σ} : PName.{u, w} P).val G ↔ z.Equiv (σ.val G) := by
  simp [← insert_empty_eq, mem_val_insert_iff hG]

/-- At a set of conditions containing `⊤`, the valuation of `{σ}` is equivalent to the singleton
of the valuation of `σ`. -/
theorem val_singleton_equiv (hG : ⊤ ∈ G) :
    (({σ} : PName.{u, w} P).val G).Equiv {σ.val G} :=
  PSet.equiv_iff_mem.2 <| by simp [mem_val_singleton_iff hG]

/-- A pre-set belongs to the valuation of the unordered pair name `{σ, τ}` at a set of conditions
containing `⊤` exactly when it is equivalent to the valuation of `σ` or to that of `τ`. -/
theorem mem_val_pair_iff (hG : ⊤ ∈ G) :
    z ∈ ({σ, τ} : PName.{u, w} P).val G ↔ z.Equiv (σ.val G) ∨ z.Equiv (τ.val G) := by
  rw [mem_val_insert_iff hG, mem_val_singleton_iff hG]

/-- At a set of conditions containing `⊤`, the valuation of the unordered pair name `{σ, τ}` is
equivalent to the pair of the valuations of `σ` and `τ`. -/
theorem val_pair_equiv (hG : ⊤ ∈ G) :
    (({σ, τ} : PName.{u, w} P).val G).Equiv {σ.val G, τ.val G} :=
  PSet.equiv_iff_mem.2 fun {_} ↦ by rw [mem_val_pair_iff hG, PSet.mem_pair]

end Insert

/-! ### The union name -/

section SUnion

variable [LE P] [Small.{w} P]

/-- The union name of `τ`: its children are the children `ρ` of the children `π` of `τ`, each
repeated once for every condition `r` that strengthens both the condition of `π` in `τ` and that
of `ρ` in `π`, the copy carrying the condition `r`. The conditions are reindexed in the universe
`w` of child indices. At an upward closed, downward directed set of conditions, its valuation is
the union of the valuation of `τ` (`TauCeti.Forcing.PName.val_sUnion_equiv`). -/
noncomputable def sUnion (τ : PName.{u, w} P) : PName.{u, w} P :=
  mk (Σ i : τ.Index, Σ j : (τ.child i).Index,
      Shrink.{w} {r : P // r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j})
    (fun k ↦ (τ.child k.1).child k.2.1) fun k ↦ ((equivShrink _).symm k.2.2).val

theorem sUnion_def (τ : PName.{u, w} P) :
    τ.sUnion = mk (Σ i : τ.Index, Σ j : (τ.child i).Index,
      Shrink.{w} {r : P // r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j})
        (fun k ↦ (τ.child k.1).child k.2.1) fun k ↦ ((equivShrink _).symm k.2.2).val :=
  (rfl)

/-- The children of the union name of `τ` are the children `(τ.child i).child j` of the children
of `τ` whose two conditions have a common strengthening. -/
theorem isChild_sUnion_iff : IsChild ρ τ.sUnion ↔
    ∃ i j, (∃ r, r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j) ∧ (τ.child i).child j = ρ := by
  simp only [sUnion_def, isChild_mk_iff, Sigma.exists, exists_const_iff]
  refine exists_congr fun i ↦ exists_congr fun j ↦ and_congr_left' ?_
  rw [← (equivShrink _).nonempty_congr, nonempty_subtype]

/-- A pre-set belongs to the valuation of the union name of `τ` at a set `G` of conditions exactly
when it is equivalent to the valuation of a child `(τ.child i).child j` of a child of `τ` for which
some condition of `G` strengthens both `τ.cond i` and `(τ.child i).cond j`. -/
theorem mem_val_sUnion_iff : z ∈ τ.sUnion.val G ↔ ∃ i j, ∃ r ∈ G,
    r ≤ τ.cond i ∧ r ≤ (τ.child i).cond j ∧ z.Equiv (((τ.child i).child j).val G) := by
  rw [sUnion_def, mem_val_iff]
  exact ⟨fun ⟨⟨i, j, k⟩, hk, hz⟩ ↦ ⟨i, j, _, hk, ((equivShrink _).symm k).property.1,
      ((equivShrink _).symm k).property.2, hz⟩,
    fun ⟨i, j, r, hr, hri, hrj, hz⟩ ↦ ⟨⟨i, j, equivShrink _ ⟨r, hri, hrj⟩⟩, by simpa using hr, hz⟩⟩

/-- At an upward closed, downward directed set of conditions, such as a filter, the valuation of
the union name of `τ` is equivalent to the union of the valuation of `τ`. -/
theorem val_sUnion_equiv (hu : IsUpperSet G) (hd : DirectedOn (· ≥ ·) G) :
    (τ.sUnion.val G).Equiv (PSet.sUnion (τ.val G)) := by
  refine PSet.equiv_iff_mem.2 fun {z} ↦ ?_
  rw [mem_val_sUnion_iff, PSet.mem_sUnion]
  constructor
  · rintro ⟨i, j, r, hr, hri, hrj, hz⟩
    exact ⟨_, val_child_mem_val (hu hri hr), mem_val_iff.2 ⟨j, hu hrj hr, hz⟩⟩
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨i, hi, hyi⟩ := mem_val_iff.1 hy
    obtain ⟨j, hj, hzj⟩ := mem_val_iff.1 ((PSet.Mem.congr_right hyi).1 hzy)
    obtain ⟨r, hr, hri, hrj⟩ := hd _ hi _ hj
    exact ⟨i, j, r, hr, hri, hrj, hzj⟩

end SUnion

end TauCeti.Forcing.PName

/-! ### Canonical names -/

namespace PSet

open TauCeti.Forcing

variable {P : Type u} [Top P]

/-- The canonical name of the empty pre-set is the empty name. -/
@[simp]
theorem toPName_empty : ((∅ : PSet.{w}).toPName : PName.{u, w} P) = ∅ := by
  rw [empty_def, toPName_mk, PName.empty_def]
  congr <;> funext a <;> exact a.elim

/-- The canonical name of `insert x y` is the name `insert` of the canonical names of `x` and
`y`. -/
@[simp]
theorem toPName_insert (x y : PSet.{w}) :
    ((insert x y).toPName : PName.{u, w} P) = insert x.toPName y.toPName := by
  cases y with
  | mk α A =>
    -- `insert x (mk α A)` is by definition the pre-set `mk (Option α) (Option.rec x A)`, for which
    -- Mathlib has no rewriting lemma.
    refine (toPName_mk (P := P) (Option α) fun o ↦ o.casesOn x A).trans ?_
    rw [PName.insert_def, toPName_mk]
    congr 1 <;> funext o <;> cases o <;> rfl

/-- The canonical name of `{x}` is the singleton name of the canonical name of `x`. -/
@[simp]
theorem toPName_singleton (x : PSet.{w}) :
    (({x} : PSet.{w}).toPName : PName.{u, w} P) = {x.toPName} := by
  simp [← insert_empty_eq]

end PSet
