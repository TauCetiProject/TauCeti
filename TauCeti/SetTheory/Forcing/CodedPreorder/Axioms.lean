/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Name
public import TauCeti.SetTheory.Forcing.PName.Extension

/-!
# The first axioms of set theory in the generic extension

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and let `G` be
a set of conditions. The generic extension `M[G]` is the extension
`TauCeti.Forcing.PName.extension P.groundNames G` by the canonical ground-name domain: the
valuations at `G` of the names coded in `M`, a substructure of the universe of sets. This file
proves that `M[G]` satisfies the axioms of Extensionality, Empty Set, Pairing, Union, Infinity and
Foundation. None of them needs `G` to be a filter, let alone generic over `M`, and Pairing and
Union need of `M` only transitivity, the Separation schema, and Pairing or Union respectively.

* **Extensionality and Foundation.** The extension by a subname-closed family is transitive
  (`TauCeti.Forcing.PName.SubnameClosed.mem_extension_of_mem`), hence extensional
  (`TauCeti.Forcing.PName.SubnameClosed.realize_extensionality_extension`), and the ground names
  are subname-closed over a transitive `M`. Every substructure of the universe of sets satisfies
  Foundation (`ZFSet.realize_foundation_substructure`).
* **Empty Set.** The empty set is a name code, so when it belongs to `M` its name is a ground name
  and `M[G]` is nonempty; a nonempty substructure of the universe of sets satisfies Empty Set.
* **Pairing.** For ground names `σ` coded by `x` and `τ` coded by `y`, and a condition `q ∈ G`, the
  set `{⟨x, q⟩, ⟨y, q⟩}` belongs to `M` by Separation and Pairing in `M`, and codes a ground name
  with valuation exactly `{σ[G], τ[G]}`
  (`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_insert_singleton`).
* **Union.** For a ground name `τ` coded by `x`, the set of the elements of the first entries of
  the pairs in `x` belongs to `M` by Separation and Union in `M`, and codes a ground name whose
  valuation contains the union of `τ[G]`
  (`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_sUnion_subset`). Its valuation can be
  larger than the union, which the Union axiom in the form used here allows; this name needs no
  hypothesis on `G`.
* **Infinity.** For nonempty `G`, the ground is contained in the extension
  (`TauCeti.Forcing.CodedPreorder.mem_extension_of_mem`), and Infinity passes from a transitive set
  to every substructure of the universe of sets containing it
  (`ZFSet.IsTransitive.realize_infinity_substructure`).

Pairing and Infinity need `G` to be nonempty: at the empty set of conditions every name has empty
valuation, and the extension `{∅}` satisfies neither.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.realize_emptySet_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_pairing_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_union_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_infinity_extension`: the generic extension of a
  transitive model of ZF satisfies Empty Set, Pairing, Union and Infinity; Empty Set, Pairing and
  Union are proved from the particular axioms of `M` they use.
* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_insert_singleton`,
  `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_sUnion_subset`: the ground names witnessing
  Pairing and Union.
* `TauCeti.Forcing.CodedPreorder.mem_extension_of_mem`: the ground is contained in the extension.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII (the names `up(σ, τ)` of unordered pairs, the union name built from the domains of
  the names in the domain of a name, and the verification of the axioms in `M[G]` from its
  transitivity and from `M ⊆ M[G]`).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the proof of
  the Generic Model Theorem).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open ZFSet FirstOrder Language

variable {M : ZFSet.{u}} {P : CodedPreorder M} {G : Set P.Cond} {σ τ : PName.{u + 1, u} P.Cond}

/-- **Empty Set in the extension.** When the empty set belongs to `M`, the extension by the ground
names at any set of conditions satisfies the Empty Set Axiom: it contains the valuation of the
name coded by the empty set. -/
theorem realize_emptySet_extension (h : (∅ : ZFSet.{u}) ∈ M) (G : Set P.Cond) :
    PName.extension P.groundNames G ⊨ set.emptySet :=
  realize_emptySet_substructure
    ⟨_, PName.mem_extension_iff.2 ⟨_, decodeName_mem_groundNames h isNameCode_empty, rfl⟩⟩

section Separation

variable (hM : M.IsTransitive)
  (hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)), M ⊨ set.separation φ)
include hM hsep

/-- **The pair name.** Over a transitive set `M` satisfying Separation and Pairing, at a nonempty
set `G` of conditions, the unordered pair of the valuations of two ground names is the valuation of
a ground name: the name coded by `{⟨x, q⟩, ⟨y, q⟩}`, for codes `x` and `y` of the two names and a
condition `q ∈ G`. -/
theorem exists_mem_groundNames_mk_val_eq_insert_singleton (hP : M ⊨ set.pairing)
    (hσ : σ ∈ P.groundNames) (hτ : τ ∈ P.groundNames) (hG : G.Nonempty) :
    ∃ ρ ∈ P.groundNames, ZFSet.mk (ρ.val G) = {ZFSet.mk (σ.val G), ZFSet.mk (τ.val G)} := by
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hσ
  obtain ⟨y, hyM, hy, rfl⟩ := mem_groundNames_iff.1 hτ
  obtain ⟨q, hq⟩ := hG
  have hqM := q.val_mem hM
  refine ⟨P.decodeName {pair x q.val, pair y q.val}, decodeName_mem_groundNames
    (hM.insert_singleton_mem_of_pairing hsep hP (hM.pair_mem_of_pairing hsep hP hxM hqM)
      (hM.pair_mem_of_pairing hsep hP hyM hqM)) ?_, ?_⟩
  · refine isNameCode_iff.2 fun z hz ↦ ?_
    rcases mem_pair.1 hz with rfl | rfl
    exacts [⟨x, q.val, q.mem_carrier, rfl, hx⟩, ⟨y, q.val, q.mem_carrier, rfl, hy⟩]
  · ext z
    rw [mem_mk_val_decodeName_iff, mem_pair]
    constructor
    · rintro ⟨σ, r, -, hσ, rfl⟩
      rcases mem_pair.1 hσ with h | h <;> obtain ⟨rfl, -⟩ := pair_inj.1 h
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨x, q, hq, mem_pair.2 (.inl rfl), rfl⟩, ⟨y, q, hq, mem_pair.2 (.inr rfl), rfl⟩]

/-- **A union name.** Over a transitive set `M` satisfying Separation and Union, at any set `G` of
conditions, the union of the valuation of a ground name `τ` is contained in the valuation of a
ground name: the name coded by the set of the elements of the first entries of the pairs in a code
of `τ`. -/
theorem exists_mem_groundNames_sUnion_subset (hU : M ⊨ set.union) (hτ : τ ∈ P.groundNames)
    (G : Set P.Cond) :
    ∃ ρ ∈ P.groundNames, ⋃₀ ZFSet.mk (τ.val G) ⊆ ZFSet.mk (ρ.val G) := by
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hτ
  -- The code collects the elements `w ∈ π` of the first entries of the pairs `⟨π, q⟩ ∈ x`, all of
  -- which lie in `⋃₀ ⋃₀ ⋃₀ x`.
  have hmem {w : ZFSet.{u}} : w ∈ (⋃₀ ⋃₀ ⋃₀ x).sep (fun w ↦ ∃ π q, pair π q ∈ x ∧ w ∈ π) ↔
      ∃ π q, pair π q ∈ x ∧ w ∈ π := by
    refine mem_sep.trans (and_iff_right_of_imp ?_)
    rintro ⟨π, q, h, hw⟩
    exact mem_sUnion_of_mem hw (mem_sUnion_of_mem (mem_singleton.2 rfl)
      (mem_sUnion_of_mem (singleton_mem_pair π q) h))
  have hdef : (Set.univ : Set M).Definable Language.set
      {v : Fin 1 → M | ∃ π q, pair π q ∈ x ∧ (v 0 : ZFSet.{u}) ∈ π} := by
    have h := Set.Definable.ofPred_const (L := Language.set)
      (p := fun (v : Fin 1 → M) (X : M) ↦
        ∃ π q : M, pair (π : ZFSet.{u}) q ∈ (X : ZFSet.{u}) ∧ (v 0 : ZFSet.{u}) ∈ (π : ZFSet.{u}))
      (Set.Definable.ofPred_exists (Set.Definable.ofPred_exists
        ((hM.definable_pair_mem Set.univ _ _ _).inter (definable_mem Set.univ _ _))))
      (Set.mem_univ ⟨x, hxM⟩)
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨π, q, h, hw⟩ ↦ ?_, fun ⟨π, q, h, hw⟩ ↦ ⟨π, q, h, hw⟩⟩
    have hpM := hM.mem_trans h hxM
    exact ⟨⟨π, hM.mem_of_pair_mem_left hpM⟩, ⟨q, hM.mem_of_pair_mem_right hpM⟩, h, hw⟩
  refine ⟨P.decodeName ((⋃₀ ⋃₀ ⋃₀ x).sep fun w ↦ ∃ π q, pair π q ∈ x ∧ w ∈ π),
    decodeName_mem_groundNames (hM.sep_mem_of_definable_of_separation hsep hdef
      (hM.sUnion_mem_of_union hsep hU (hM.sUnion_mem_of_union hsep hU
        (hM.sUnion_mem_of_union hsep hU hxM))))
      (isNameCode_iff.2 fun w hw ↦ ?_), fun z hz ↦ ?_⟩
  · obtain ⟨π, q, h, hw⟩ := hmem.1 hw
    exact isNameCode_iff.1 (hx.of_pair_mem h).1 w hw
  · obtain ⟨Y, hY, hz⟩ := mem_sUnion.1 hz
    obtain ⟨π, q, -, hπ, rfl⟩ := mem_mk_val_decodeName_iff.1 hY
    obtain ⟨σ, r, hr, hσ, rfl⟩ := mem_mk_val_decodeName_iff.1 hz
    exact mem_mk_val_decodeName_iff.2 ⟨σ, r, hr, hmem.2 ⟨π, q.val, hπ, hσ⟩, rfl⟩

/-- **Pairing in the extension.** Over a transitive set `M` satisfying Separation and Pairing, the
extension by the ground names at a nonempty set of conditions satisfies the Axiom of Pairing. -/
theorem realize_pairing_extension (hP : M ⊨ set.pairing) (hG : G.Nonempty) :
    PName.extension P.groundNames G ⊨ set.pairing := by
  rw [set.realize_pairing]
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨σ, hσ, rfl⟩ := PName.mem_extension_iff.1 ha
  obtain ⟨τ, hτ, rfl⟩ := PName.mem_extension_iff.1 hb
  obtain ⟨ρ, hρ, he⟩ := exists_mem_groundNames_mk_val_eq_insert_singleton hM hsep hP hσ hτ hG
  exact ⟨⟨_, PName.mem_extension_iff.2 ⟨ρ, hρ, rfl⟩⟩, by simp [he], by simp [he]⟩

/-- **Union in the extension.** Over a transitive set `M` satisfying Separation and Union, the
extension by the ground names at any set of conditions satisfies the Axiom of Union. -/
theorem realize_union_extension (hU : M ⊨ set.union) (G : Set P.Cond) :
    PName.extension P.groundNames G ⊨ set.union := by
  rw [set.realize_union]
  rintro ⟨F, hF⟩
  obtain ⟨τ, hτ, rfl⟩ := PName.mem_extension_iff.1 hF
  obtain ⟨ρ, hρ, hsub⟩ := exists_mem_groundNames_sUnion_subset hM hsep hU hτ G
  refine ⟨⟨_, PName.mem_extension_iff.2 ⟨ρ, hρ, rfl⟩⟩, fun Y z hz hY ↦ ?_⟩
  simp only [relMap_mem_substructure, Matrix.cons_val_zero, Matrix.cons_val_one] at hz hY ⊢
  exact hsub (mem_sUnion_of_mem hz hY)

end Separation

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **The ground lies in the extension.** Over a transitive model `M` of ZF, at a nonempty set of
conditions, every element of `M` belongs to the extension by the ground names. -/
theorem mem_extension_of_mem (hG : G.Nonempty) {y : ZFSet.{u}} (hy : y ∈ M) :
    y ∈ PName.extension P.groundNames G :=
  PName.mem_extension_iff.2 (P.exists_mem_groundNames_mk_val_eq hM hG hy)

/-- **Infinity in the extension.** Over a transitive model `M` of ZF, the extension by the ground
names at a nonempty set of conditions satisfies the Axiom of Infinity: it contains `M`, whose
witness of Infinity is one for the extension. -/
theorem realize_infinity_extension (hG : G.Nonempty) :
    PName.extension P.groundNames G ⊨ set.infinity :=
  hM.realize_infinity_substructure (Theory.realize_sentence_of_mem Theory.zf (by simp))
    fun _ hy ↦ mem_extension_of_mem hM hG hy

end Ground

end TauCeti.Forcing.CodedPreorder
