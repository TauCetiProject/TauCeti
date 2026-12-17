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
Foundation, and constructs ground names for the empty set, unordered pairs, unions and an inductive
set, with their valuation equations. None of the axioms needs `G` to be a filter, let alone
generic over `M`, and Pairing and Union need of `M` only transitivity, the Separation schema, and
Pairing or Union respectively.

* **Extensionality and Foundation.** The extension by a subname-closed family is transitive
  (`TauCeti.Forcing.PName.SubnameClosed.mem_extension_of_mem`), hence extensional, and the ground
  names are subname-closed over a transitive `M`. Every substructure of the universe of sets
  satisfies Foundation (`ZFSet.realize_foundation_substructure`).
* **Empty Set.** The empty set is a name code whose name has empty valuation at every `G`
  (`TauCeti.Forcing.CodedPreorder.mk_val_decodeName_empty`).
* **Pairing.** For ground names `σ` coded by `x` and `τ` coded by `y`, and a condition `q ∈ G`, the
  set `{⟨x, q⟩, ⟨y, q⟩}` belongs to `M` by Separation and Pairing in `M`, and codes a ground name
  with valuation exactly `{σ[G], τ[G]}`
  (`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_insert_singleton`).
* **Union.** For a ground name `τ` coded by `x`, the set of the elements of the first entries of
  the pairs in `x` belongs to `M` by Separation and Union in `M`, and codes a ground name whose
  valuation contains the union of `τ[G]` for every `G`
  (`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_sUnion_subset`); this suffices for the
  Union axiom. Kunen's union name, coded by `TauCeti.Forcing.CodedPreorder.sUnionCode x`, codes
  each grandchild `⟨σ, p⟩ ∈ π` of `⟨π, q⟩ ∈ x` at every common strengthening `r` of `p` and `q`;
  its valuation is exactly the union of `τ[G]` at every upward closed, downward directed `G`, such
  as a filter (`TauCeti.Forcing.CodedPreorder.mk_val_decodeName_sUnionCode`), and over a model of
  ZF it is a ground name (`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_sUnion`).
* **Infinity.** For nonempty `G`, the ground is contained in the extension
  (`TauCeti.Forcing.CodedPreorder.mem_extension_of_mem`), and Infinity passes from a transitive set
  to every substructure of the universe of sets containing it
  (`ZFSet.IsTransitive.realize_infinity_substructure`). The check name of an inductive set of `M`
  built from a condition `q` has that set as valuation at every `G` containing `q`
  (`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_inductive`).

Pairing and Infinity need `G` to be nonempty: at the empty set of conditions every name has empty
valuation, and the extension `{∅}` satisfies neither.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.realize_extensionality_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_foundation_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_emptySet_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_pairing_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_union_extension`,
  `TauCeti.Forcing.CodedPreorder.realize_infinity_extension`: the generic extension of a
  transitive model of ZF satisfies Extensionality, Foundation, Empty Set, Pairing, Union and
  Infinity; all but Infinity are proved from the particular properties of `M` they use.
* `TauCeti.Forcing.CodedPreorder.mk_val_decodeName_empty`,
  `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_insert_singleton`,
  `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_sUnion_subset`,
  `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_sUnion`,
  `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_inductive`: the ground names for
  the empty set, pairs, unions and an inductive set, with their valuations.
* `TauCeti.Forcing.CodedPreorder.sUnionCode`, `TauCeti.Forcing.CodedPreorder.sUnionCode_mem`,
  `TauCeti.Forcing.CodedPreorder.mk_val_decodeName_sUnionCode`: the code of Kunen's union name, an
  element of a transitive model of ZF containing the code it is built from, and its valuation.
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

/-- **Extensionality in the extension.** Over a transitive set `M`, the extension by the ground
names at any set of conditions satisfies Extensionality. -/
theorem realize_extensionality_extension (hM : M.IsTransitive) (G : Set P.Cond) :
    PName.extension P.groundNames G ⊨ set.extensionality :=
  (subnameClosed_groundNames hM).realize_extensionality_extension

/-- **Foundation in the extension.** The extension by the ground names at any set of conditions
satisfies Foundation. -/
theorem realize_foundation_extension (G : Set P.Cond) :
    PName.extension P.groundNames G ⊨ set.foundation :=
  realize_foundation_substructure _

/-- **The empty name.** The name coded by the empty set has empty valuation at every set of
conditions. -/
@[simp]
theorem mk_val_decodeName_empty (G : Set P.Cond) : ZFSet.mk ((P.decodeName ∅).val G) = ∅ :=
  (eq_empty _).2 fun _ h ↦ by simpa using mem_mk_val_decodeName_iff.1 h

/-- **Empty Set in the extension.** When the empty set belongs to `M`, the extension by the ground
names at any set of conditions satisfies the Empty Set Axiom. -/
theorem realize_emptySet_extension (h : (∅ : ZFSet.{u}) ∈ M) (G : Set P.Cond) :
    PName.extension P.groundNames G ⊨ set.emptySet := by
  -- The witness is the valuation of the name coded by the empty set.
  rw [set.realize_emptySet]
  refine ⟨⟨_, PName.mem_extension_iff.2 ⟨_, decodeName_mem_groundNames h isNameCode_empty, rfl⟩⟩,
    fun y hy ↦ ?_⟩
  simp only [relMap_mem_substructure, Matrix.cons_val_zero, Matrix.cons_val_one,
    mk_val_decodeName_empty] at hy
  exact notMem_empty _ hy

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

/-! ### Kunen's union name -/

section SUnionCode

variable {x : ZFSet.{u}}

variable (P) in
/-- The *union code* of a set `x`: the set of pairs `⟨σ, r⟩` for which `x` contains a pair
`⟨π, q⟩`, `π` contains a pair `⟨σ, p⟩`, and `r` is a condition with `r ≤ q` and `r ≤ p`. When `x`
codes a name `τ`, it codes Kunen's union name of `τ`, whose valuation at a filter is the union of
that of `τ` (`TauCeti.Forcing.CodedPreorder.mk_val_decodeName_sUnionCode`). -/
noncomputable def sUnionCode (x : ZFSet.{u}) : ZFSet.{u} :=
  (prod (⋃₀ ⋃₀ ⋃₀ ⋃₀ ⋃₀ x) P.carrier).sep fun w ↦ ∃ σ r π q p, w = pair σ r ∧ pair π q ∈ x ∧
    pair σ p ∈ π ∧ pair r q ∈ (P.rel : ZFSet.{u}) ∧ pair r p ∈ (P.rel : ZFSet.{u})

/-- The elements of the union code of `x` are the pairs `⟨σ, r⟩` with `⟨σ, p⟩ ∈ π`, `⟨π, q⟩ ∈ x`,
`r ≤ q` and `r ≤ p`. -/
theorem mem_sUnionCode {w : ZFSet.{u}} : w ∈ P.sUnionCode x ↔ ∃ σ r π q p, w = pair σ r ∧
    pair π q ∈ x ∧ pair σ p ∈ π ∧ pair r q ∈ (P.rel : ZFSet.{u}) ∧
      pair r p ∈ (P.rel : ZFSet.{u}) := by
  refine mem_sep.trans (and_iff_right_of_imp ?_)
  rintro ⟨σ, r, π, q, p, rfl, hπ, hσ, hrq, -⟩
  -- `σ ∈ {σ} ∈ ⟨σ, p⟩ ∈ π ∈ {π} ∈ ⟨π, q⟩ ∈ x`.
  refine pair_mem_prod.2 ⟨?_, (P.mem_carrier_of_pair_mem_rel hrq).1⟩
  exact mem_sUnion_of_mem (mem_singleton.2 rfl) <| mem_sUnion_of_mem (singleton_mem_pair σ p) <|
    mem_sUnion_of_mem hσ <| mem_sUnion_of_mem (mem_singleton.2 rfl) <|
      mem_sUnion_of_mem (singleton_mem_pair π q) hπ

/-- The union code of a name code is a name code. -/
theorem isNameCode_sUnionCode (hx : P.IsNameCode x) : P.IsNameCode (P.sUnionCode x) := by
  refine isNameCode_iff.2 fun w hw ↦ ?_
  obtain ⟨σ, r, π, q, p, rfl, hπ, hσ, hrq, -⟩ := mem_sUnionCode.1 hw
  exact ⟨σ, r, (P.mem_carrier_of_pair_mem_rel hrq).1, rfl,
    ((hx.of_pair_mem hπ).1.of_pair_mem hσ).1⟩

/-- **The valuation of the union name.** At an upward closed, downward directed set `G` of
conditions, such as a filter, the valuation of the name coded by the union code of `x` is the union
of the valuation of the name coded by `x`. -/
theorem mk_val_decodeName_sUnionCode {G : Set P.Cond} (hu : IsUpperSet G)
    (hd : DirectedOn (· ≥ ·) G) :
    ZFSet.mk ((P.decodeName (P.sUnionCode x)).val G) = ⋃₀ ZFSet.mk ((P.decodeName x).val G) := by
  ext z
  rw [mem_mk_val_decodeName_iff, mem_sUnion]
  constructor
  · rintro ⟨σ, r, hr, hσr, rfl⟩
    obtain ⟨σ', r', π, q, p, he, hπ, hσ, hrq, hrp⟩ := mem_sUnionCode.1 hσr
    obtain ⟨rfl, hr'⟩ := pair_inj.1 he
    rw [← hr'] at hrq hrp
    let q' : P.Cond := ⟨q, (P.mem_carrier_of_pair_mem_rel hrq).2⟩
    let p' : P.Cond := ⟨p, (P.mem_carrier_of_pair_mem_rel hrp).2⟩
    exact ⟨_, mem_mk_val_decodeName_iff.2 ⟨π, q', hu (show r ≤ q' from hrq) hr, hπ, rfl⟩,
      mem_mk_val_decodeName_iff.2 ⟨σ, p', hu (show r ≤ p' from hrp) hr, hσ, rfl⟩⟩
  · rintro ⟨Y, hY, hz⟩
    obtain ⟨π, q, hq, hπ, rfl⟩ := mem_mk_val_decodeName_iff.1 hY
    obtain ⟨σ, p, hp, hσ, rfl⟩ := mem_mk_val_decodeName_iff.1 hz
    obtain ⟨r, hr, hrq, hrp⟩ := hd q hq p hp
    exact ⟨σ, r, hr, mem_sUnionCode.2 ⟨σ, r.val, π, q.val, p.val, rfl, hπ, hσ, hrq, hrp⟩, rfl⟩

/-- **The union code in a transitive model of ZF.** The union code of an element of a transitive
model `M` of ZF is an element of `M`. -/
theorem sUnionCode_mem (hM : M.IsTransitive) [M ⊨ Theory.zf] (hxM : x ∈ M) :
    P.sUnionCode x ∈ M := by
  refine hM.sep_mem_of_definable ?_ (hM.prod_mem (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem
    (hM.sUnion_mem (hM.sUnion_mem hxM))))) P.carrier.prop)
  -- The defining predicate projects a conjunction of atomic conditions on eight entries
  -- `w, x, R, σ, r, π, q, p`, where `R` is the code of the order.
  have h : (Set.univ : Set M).Definable Language.set {u : Fin 8 → M |
      u 1 = ⟨x, hxM⟩ ∧ u 2 = P.rel ∧ (u 0 : ZFSet.{u}) = pair (u 3 : ZFSet.{u}) (u 4) ∧
        pair (u 5 : ZFSet.{u}) (u 6) ∈ (u 1 : ZFSet.{u}) ∧
        pair (u 3 : ZFSet.{u}) (u 7) ∈ (u 5 : ZFSet.{u}) ∧
        pair (u 4 : ZFSet.{u}) (u 6) ∈ (u 2 : ZFSet.{u}) ∧
        pair (u 4 : ZFSet.{u}) (u 7) ∈ (u 2 : ZFSet.{u})} :=
    ((Set.DefinableFun.proj Language.set (i := 1)).ofPred_eq_const (Set.mem_univ _)).inter <|
      ((Set.DefinableFun.proj Language.set (i := 2)).ofPred_eq_const (Set.mem_univ _)).inter <|
        (hM.definable_eq_pair _ 3 4 0).inter <| (hM.definable_pair_mem _ 5 6 1).inter <|
          (hM.definable_pair_mem _ 3 7 5).inter <| (hM.definable_pair_mem _ 4 6 2).inter <|
            hM.definable_pair_mem _ 4 7 2
  convert h.image_comp (fun _ : Fin 1 ↦ (0 : Fin 8)) using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨σ, r, π, q, p, he, hπ, hσ, hrq, hrp⟩
    have hπq := hM.mem_trans hπ hxM
    have hσp := hM.mem_trans hσ (hM.mem_of_pair_mem_left hπq)
    refine ⟨![v 0, ⟨x, hxM⟩, P.rel, ⟨σ, hM.mem_of_pair_mem_left hσp⟩,
      ⟨r, hM.mem_of_pair_mem_left (hM.mem_trans hrq P.rel.prop)⟩,
      ⟨π, hM.mem_of_pair_mem_left hπq⟩, ⟨q, hM.mem_of_pair_mem_right hπq⟩,
      ⟨p, hM.mem_of_pair_mem_right hσp⟩], ⟨rfl, rfl, he, hπ, hσ, hrq, hrp⟩, ?_⟩
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  · rintro ⟨u, ⟨hu1, hu2, he, hπ, hσ, hrq, hrp⟩, rfl⟩
    rw [hu1] at hπ
    rw [hu2] at hrq hrp
    exact ⟨u 3, u 4, u 5, u 6, u 7, he, hπ, hσ, hrq, hrp⟩

end SUnionCode

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **The ground lies in the extension.** Over a transitive model `M` of ZF, at a nonempty set of
conditions, every element of `M` belongs to the extension by the ground names. -/
theorem mem_extension_of_mem (hG : G.Nonempty) {y : ZFSet.{u}} (hy : y ∈ M) :
    y ∈ PName.extension P.groundNames G :=
  PName.mem_extension_iff.2 (P.exists_mem_groundNames_mk_val_eq hM hG hy)

/-- **The union name.** Over a transitive model `M` of ZF, the union of the valuation of a ground
name `τ` is the valuation of a single ground name at every upward closed, downward directed set of
conditions, such as a filter: the name coded by the union code of a code of `τ`. -/
theorem exists_mem_groundNames_mk_val_eq_sUnion (hτ : τ ∈ P.groundNames) :
    ∃ ρ ∈ P.groundNames, ∀ G : Set P.Cond, IsUpperSet G → DirectedOn (· ≥ ·) G →
      ZFSet.mk (ρ.val G) = ⋃₀ ZFSet.mk (τ.val G) := by
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hτ
  exact ⟨_, decodeName_mem_groundNames (sUnionCode_mem hM hxM) (isNameCode_sUnionCode hx),
    fun _ ↦ mk_val_decodeName_sUnionCode⟩

/-- **An inductive name.** Over a transitive model `M` of ZF, for a condition `q`, some set
`I ∈ M` containing `∅` and closed under `y ↦ y ∪ {y}` is the valuation of a ground name at every
set of conditions containing `q`. -/
theorem exists_mem_groundNames_mk_val_eq_inductive (q : P.Cond) :
    ∃ ρ ∈ P.groundNames, ∃ I ∈ M, ∅ ∈ I ∧ (∀ y ∈ I, insert y y ∈ I) ∧
      ∀ G : Set P.Cond, q ∈ G → ZFSet.mk (ρ.val G) = I := by
  obtain ⟨I, hIM, h0, hs⟩ := hM.exists_mem_of_realize_infinity
    (Theory.realize_sentence_of_mem Theory.zf (by simp))
  exact ⟨_, decodeName_checkCode_mem_groundNames hM q.mem_carrier hIM, I, hIM, h0, hs,
    fun _ hq ↦ mk_val_decodeName_checkCode hq I⟩

/-- **Infinity in the extension.** Over a transitive model `M` of ZF, the extension by the ground
names at a nonempty set of conditions satisfies the Axiom of Infinity. -/
theorem realize_infinity_extension (hG : G.Nonempty) :
    PName.extension P.groundNames G ⊨ set.infinity :=
  -- The extension contains `M`, whose witness of Infinity is one for the extension.
  hM.realize_infinity_substructure (Theory.realize_sentence_of_mem Theory.zf (by simp))
    fun _ hy ↦ mem_extension_of_mem hM hG hy

end Ground

end TauCeti.Forcing.CodedPreorder
