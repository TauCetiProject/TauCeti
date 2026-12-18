/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Collection
public import TauCeti.SetTheory.Forcing.CodedPreorder.Truth

/-!
# Replacement in the generic extension

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and `G` a filter
of conditions generic over `M`. This file proves that the extension `M[G]`, the valuations at `G`
of the ground names (`TauCeti.Forcing.CodedPreorder.groundNames`), satisfies every instance of the
Replacement schema (`TauCeti.Forcing.CodedPreorder.realize_replacement_extension`).

It follows from the **collection of names** in the ground
(`TauCeti.Forcing.CodedPreorder.exists_forall_realize_toExtension_imp_exists_mem`). Let `σ` be a
ground name coded by `x ∈ M`, and `φ(X, Y)` a formula with parameters assigned ground names `v`.
The relation between a pair `⟨π, p⟩`, of a set `π` and a condition `p`, and a set `c` saying that
`π` and `c` are name codes and `p` forces `φ(π, c)` at `v` is definable over `M`, by the
definability of forcing (`TauCeti.Forcing.CodedPreorder.definable_forces_sumElim`). By Collection
in `M` (`ZFSet.IsTransitive.exists_mem_forall_exists_mem_of_definable`), applied to the pairs
`⟨π, p⟩` with `π` in `⋃₀ ⋃₀ x`, which contains the first entries of the pairs in `x`, some set
`S ∈ M` contains, for each such pair with a witness `c ∈ M`, a witness. The *collecting name* of
`S`, coded by `TauCeti.Forcing.CodedPreorder.collectCode S`, the pairs `⟨c, p⟩` of a name code
`c ∈ S` and a condition `p`, is a ground name. For every `G` generic over `M`, it collects
witnesses: if `X ∈ σ[G]` and `φ(X, Y)` holds in `M[G]` for some `Y`, then `X` is the valuation of
the name coded by the first entry `π` of a pair of `x`, and, by the truth lemma
(`TauCeti.Forcing.CodedPreorder.formula_realize_toExtension_iff_exists_forces`), some `p ∈ G`
forces `φ(π, ρ)` for a ground name `ρ` with valuation `Y`. Then `S` contains a code `c` such that
`p` forces `φ(π, c)`, the valuation at `G` of the name coded by `c` belongs to the valuation of
the collecting name since `p ∈ G`, and `φ` holds of it in `M[G]`, again by the truth lemma.

This is Collection in `M[G]`, with a ground name bounding the witnesses for all `G` at once; it
gives Replacement, which asks for the witnesses only when they are unique. No Choice is needed in
`M`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.collectCode`: the name code of the pairs `⟨c, p⟩` with `c ∈ S` a
  name code and `p` a condition.
* `TauCeti.Forcing.CodedPreorder.mem_collectCode`,
  `TauCeti.Forcing.CodedPreorder.isNameCode_collectCode`,
  `TauCeti.Forcing.CodedPreorder.collectCode_mem`,
  `TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_collectCode`: its elements, that it is a
  name code, that it belongs to the ground when `S` does, and its valuations.
* `TauCeti.Forcing.CodedPreorder.exists_forall_realize_toExtension_imp_exists_mem`: collection of
  names, a ground name collecting witnesses of a formula in every generic extension.
* `TauCeti.Forcing.CodedPreorder.realize_replacement_extension`: the generic extension satisfies
  the Replacement schema.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §4 (Replacement in `M[G]`, from a ground set `S` of names bounded in rank that
  collects witnesses, with the collecting name `S × {1}`).
* Asaf Karagila, *Forcing and Symmetric Extensions*, Theorem 2.22, the Replacement part of its
  proof.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the
  Replacement part of the proof of the Generic Model Theorem (Theorem 14.5).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet Order

variable {M : ZFSet.{u}} {P : CodedPreorder M} {S : ZFSet.{u}}

/-! ### The collecting name of a set of name codes -/

variable (P) in
/-- The **collecting name** of a set `S`: the set of pairs `⟨c, p⟩` of a name code `c ∈ S` and a
condition `p`. At a nonempty set `G` of conditions, its valuation consists of the valuations of the
names coded by the name codes in `S`
(`TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_collectCode`). Every condition stands in for
a weakest condition, which `P` need not have. -/
noncomputable def collectCode (S : ZFSet.{u}) : ZFSet.{u} :=
  prod (S.sep P.IsNameCode) (P.carrier : ZFSet.{u})

/-- The elements of the collecting name of `S` are the pairs `⟨c, p⟩` of a name code `c ∈ S` and a
condition `p`. -/
theorem mem_collectCode {w : ZFSet.{u}} : w ∈ P.collectCode S ↔
    ∃ c ∈ S, P.IsNameCode c ∧ ∃ p : P.Cond, w = pair c p.val := by
  simp only [collectCode, mem_prod, mem_sep, and_assoc]
  exact exists_congr fun c ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨p, hp, he⟩ ↦ ⟨⟨p, hp⟩, he⟩, fun ⟨p, he⟩ ↦ ⟨p.val, p.mem_carrier, he⟩⟩

/-- A pair `⟨c, p⟩` with `p` a condition belongs to the collecting name of `S` exactly when `c` is
a name code in `S`. -/
@[simp]
theorem pair_mem_collectCode {c : ZFSet.{u}} {p : P.Cond} :
    pair c p.val ∈ P.collectCode S ↔ c ∈ S ∧ P.IsNameCode c := by
  simp [collectCode, p.mem_carrier]

/-- The collecting name of a set is a name code. -/
theorem isNameCode_collectCode : P.IsNameCode (P.collectCode S) := by
  refine isNameCode_iff.2 fun w hw ↦ ?_
  obtain ⟨c, -, hc, q, rfl⟩ := mem_collectCode.1 hw
  exact ⟨c, q.val, q.mem_carrier, rfl, hc⟩

/-- Over a transitive model `M` of ZF, the collecting name of an element of `M` is an element of
`M`. -/
theorem collectCode_mem (hM : M.IsTransitive) [M ⊨ Theory.zf] (hS : S ∈ M) :
    P.collectCode S ∈ M :=
  hM.prod_mem (hM.sep_mem_of_definable (definable_isNameCode hM) hS) P.carrier.prop

/-- **Valuations of a collecting name.** At a nonempty set `G` of conditions, a set belongs to the
valuation of the collecting name of `S` exactly when it is the valuation of the name coded by a
name code in `S`. -/
theorem mem_mk_val_decodeName_collectCode {G : Set P.Cond} (hG : G.Nonempty) {z : ZFSet.{u}} :
    z ∈ ZFSet.mk ((P.decodeName (P.collectCode S)).val G) ↔
      ∃ c ∈ S, P.IsNameCode c ∧ z = ZFSet.mk ((P.decodeName c).val G) := by
  rw [mem_mk_val_decodeName_iff]
  obtain ⟨q, hq⟩ := hG
  constructor
  · rintro ⟨c, p, -, hc, rfl⟩
    exact ⟨c, (pair_mem_collectCode.1 hc).1, (pair_mem_collectCode.1 hc).2, rfl⟩
  · rintro ⟨c, hc, hc', rfl⟩
    exact ⟨c, q, hq, pair_mem_collectCode.2 ⟨hc, hc'⟩, rfl⟩

/-! ### Collection of names and Replacement in the generic extension -/

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf] {α : Type*} [Finite α]
include hM

/-- **Collecting forced witnesses in the ground.** For a formula `φ` with parameters assigned the
ground names `v` and two further variables, and an element `X` of the ground, some element `S` of
the ground contains, for each name code `π ∈ X` and condition `p` forcing `φ(π, ρ)` for some ground
name `ρ`, a code of a ground name `ρ'` such that `p` forces `φ(π, ρ')`. -/
private theorem exists_mem_forall_forces_imp_exists_mem (φ : Language.set.Formula (α ⊕ Fin 2))
    (v : α → P.groundNames) {X : ZFSet.{u}} (hX : X ∈ M) :
    ∃ S ∈ M, ∀ π ∈ X, ∀ (p : P.Cond) (τ ρ : P.groundNames), P.IsNameCode π →
      P.decodeName π = τ → PName.Forces P.groundNames φ (Sum.elim v ![τ, ρ]) Fin.elim0 p →
      ∃ c ∈ S, ∃ ρ' : P.groundNames, P.IsNameCode c ∧ P.decodeName c = ρ' ∧
        PName.Forces P.groundNames φ (Sum.elim v ![τ, ρ']) Fin.elim0 p := by
  -- Collection in `M` for the relation between a pair `⟨π, p⟩` and a set `c` saying that `p` is a
  -- condition, `π` and `c` are name codes, and `p` forces `φ` at `v` and the names they code.
  have hcoll := hM.exists_mem_forall_exists_mem_of_definable (R := fun a c ↦
    ∃ π p : M, a = pair (π : ZFSet.{u}) p ∧ ∃ (hc : (p : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}))
      (τ : Fin 2 → P.groundNames), ((P.IsNameCode π ∧ P.decodeName π = τ 0) ∧
        P.IsNameCode c ∧ P.decodeName c = τ 1) ∧
      PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 ⟨p, hc⟩) ?_
    (hM.prod_mem hX P.carrier.prop)
  · obtain ⟨S, hSM, hS⟩ := hcoll
    refine ⟨S, hSM, fun π hπ p τ ρ hπc hτ hF ↦ ?_⟩
    obtain ⟨c₀, hc₀M, hc₀, hρ⟩ := mem_groundNames_iff.1 ρ.prop
    obtain ⟨c, hcS, π', p', he, hc, τ', ⟨⟨-, hτ'0⟩, hcc, hτ'1⟩, hF'⟩ := hS (pair π p.val)
      (pair_mem_prod.2 ⟨hπ, p.mem_carrier⟩) ⟨c₀, hc₀M, ⟨π, hM.mem_trans hπ hX⟩,
        ⟨p.val, p.val_mem hM⟩, rfl, p.mem_carrier, ![τ, ρ], ⟨⟨hπc, hτ⟩, hc₀, hρ⟩, hF⟩
    obtain ⟨hπ', hp'⟩ := pair_inj.1 he
    obtain rfl : π = π' := hπ'
    obtain rfl : p = ⟨p', hc⟩ := Cond.ext hp'
    have hτ' : τ' = ![τ, τ' 1] := by
      funext i
      match i with
      | 0 => exact Subtype.ext (hτ'0.symm.trans hτ)
      | 1 => rfl
    rw [hτ'] at hF'
    exact ⟨c, hcS, τ' 1, hcc, hτ'1, hF'⟩
  -- The entries of the tuples below are `u 0`, `u 1`, then `π`, then `p`.
  have hF : (Set.univ : Set M).Definable Language.set {w : (Fin 2 ⊕ Unit) ⊕ Unit → M |
      ∃ (hc : (w (Sum.inr ()) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}))
        (τ : Fin 2 → P.groundNames), ((P.IsNameCode (w (Sum.inl (Sum.inr ()))) ∧
          P.decodeName (w (Sum.inl (Sum.inr ()))) = τ 0) ∧
          P.IsNameCode (w (Sum.inl (Sum.inl 1))) ∧ P.decodeName (w (Sum.inl (Sum.inl 1))) = τ 1) ∧
        PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 ⟨w (Sum.inr ()), hc⟩} := by
    simpa [Fin.forall_fin_two] using (definable_forces_sumElim (P := P) hM φ v).preimage_comp
      (fun j : Option (Fin 2) ↦ j.elim (Sum.inr ()) ![Sum.inl (Sum.inr ()), Sum.inl (Sum.inl 1)])
  exact Set.Definable.ofPred_exists (L := Language.set) (Set.Definable.ofPred_exists
    (L := Language.set)
      ((hM.definable_eq_pair _ (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl 0))).inter hF))

/-- **Collection of names.** Let `M` be a transitive model of ZF and `P` a preorder coded in `M`.
For a formula `φ` of set theory with two variables and parameters indexed by a finite type,
assigned ground names `v`, and a ground name `σ`, some ground name `β` collects witnesses of `φ` in
every generic extension: for every filter `G` generic over `M` and ground names `π` and `ρ`, if
`π[G] ∈ σ[G]` and `φ(π[G], ρ[G])` holds in `M[G]` at the valuations of `v`, then
`φ(π[G], ρ'[G])` holds for some ground name `ρ'` with `ρ'[G] ∈ β[G]`. -/
theorem exists_forall_realize_toExtension_imp_exists_mem (φ : Language.set.Formula (α ⊕ Fin 2))
    (v : α → P.groundNames) (σ : P.groundNames) :
    ∃ β : P.groundNames, ∀ G : PFilter P.Cond, G.IsGeneric P.codedDenseSets →
      ∀ π ρ : P.groundNames,
        (PName.toExtension (G : Set P.Cond) π : ZFSet.{u}) ∈
          (PName.toExtension (G : Set P.Cond) σ : ZFSet.{u}) →
        φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v)
          ![PName.toExtension (G : Set P.Cond) π, PName.toExtension (G : Set P.Cond) ρ]) →
        ∃ ρ' : P.groundNames, (PName.toExtension (G : Set P.Cond) ρ' : ZFSet.{u}) ∈
            (PName.toExtension (G : Set P.Cond) β : ZFSet.{u}) ∧
          φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v)
            ![PName.toExtension (G : Set P.Cond) π, PName.toExtension (G : Set P.Cond) ρ']) := by
  obtain ⟨x, hxM, hx, hσ⟩ := mem_groundNames_iff.1 σ.prop
  -- Collect witnesses for the first entries `π` of the pairs in `x`, which lie in `⋃₀ ⋃₀ x`.
  obtain ⟨S, hSM, hS⟩ :=
    exists_mem_forall_forces_imp_exists_mem hM φ v (hM.sUnion_mem (hM.sUnion_mem hxM))
  refine ⟨⟨P.decodeName (P.collectCode S),
    decodeName_mem_groundNames (collectCode_mem hM hSM) isNameCode_collectCode⟩,
    fun G hG π ρ hπ hφ ↦ ?_⟩
  -- The truth lemma at the parameters `v` and the names `τ`.
  have htruth (τ : Fin 2 → P.groundNames) :
      φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v)
          ![PName.toExtension (G : Set P.Cond) (τ 0), PName.toExtension (G : Set P.Cond) (τ 1)]) ↔
        ∃ p ∈ G, PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 p := by
    have he : ![PName.toExtension (G : Set P.Cond) (τ 0),
        PName.toExtension (G : Set P.Cond) (τ 1)] = PName.toExtension (G : Set P.Cond) ∘ τ := by
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
    rw [he, ← Sum.comp_elim, formula_realize_toExtension_iff_exists_forces hM hG]
  -- `π[G]` is the valuation of the name coded by the first entry `π'` of a pair `⟨π', q⟩ ∈ x`.
  rw [PName.coe_toExtension, PName.coe_toExtension, ← hσ, mem_mk_val_decodeName_iff] at hπ
  obtain ⟨π', q, -, hπ', he⟩ := hπ
  have hπ'c : P.IsNameCode π' := (hx.of_pair_mem hπ').1
  let τ : P.groundNames := ⟨P.decodeName π',
    decodeName_mem_groundNames (hM.mem_of_pair_mem_left (hM.mem_trans hπ' hxM)) hπ'c⟩
  have hτ : PName.toExtension (G : Set P.Cond) τ = PName.toExtension (G : Set P.Cond) π :=
    Subtype.ext (by rw [PName.coe_toExtension, PName.coe_toExtension, he])
  -- Some `p ∈ G` forces `φ(π', ρ)`, so `p` forces `φ(π', ρ')` for a name `ρ'` coded in `S`.
  obtain ⟨p, hp, hF⟩ := (htruth ![τ, ρ]).1 (by simpa [hτ] using hφ)
  obtain ⟨c, hcS, ρ', hcc, hρ', hF'⟩ := hS π' (mem_sUnion_of_mem (mem_singleton.2 rfl)
    (mem_sUnion_of_mem (singleton_mem_pair π' q.val) hπ')) p τ ρ hπ'c rfl hF
  refine ⟨ρ', ?_, ?_⟩
  · rw [PName.coe_toExtension, PName.coe_toExtension, ← hρ']
    exact mem_mk_val_decodeName_iff.2 ⟨c, p, hp, pair_mem_collectCode.2 ⟨hcS, hcc⟩, rfl⟩
  · rw [← hτ]
    exact (htruth ![τ, ρ']).2 ⟨p, hp, hF'⟩

/-- **The generic extension satisfies Replacement.** Let `M` be a transitive model of ZF, `P` a
preorder coded in `M`, and `G` a filter generic over `M`. The extension `M[G]`, the valuations at
`G` of the ground names, satisfies the instance of the Replacement schema for every formula of set
theory whose parameters are indexed by a finite type. -/
theorem realize_replacement_extension {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets)
    (φ : Language.set.Formula (α ⊕ Fin 2)) :
    PName.extension P.groundNames G ⊨ set.replacement φ := by
  rw [set.realize_replacement]
  intro w A hA
  -- Write the parameters and the domain as valuations of ground names.
  obtain ⟨v, rfl⟩ : ∃ v : α → P.groundNames, PName.toExtension (G : Set P.Cond) ∘ v = w :=
    ⟨_, funext fun a ↦ Function.surjInv_eq (PName.toExtension_surjective _) (w a)⟩
  obtain ⟨σ, rfl⟩ := PName.toExtension_surjective (G : Set P.Cond) A
  obtain ⟨β, hβ⟩ := exists_forall_realize_toExtension_imp_exists_mem hM φ v σ
  refine ⟨PName.toExtension (G : Set P.Cond) β, fun X hX ↦ ?_⟩
  obtain ⟨π, rfl⟩ := PName.toExtension_surjective (G : Set P.Cond) X
  obtain ⟨Y, hY, -⟩ := hA _ hX
  obtain ⟨ρ, rfl⟩ := PName.toExtension_surjective (G : Set P.Cond) Y
  rw [ZFSet.relMap_mem_substructure] at hX
  obtain ⟨ρ', hρ', hφ'⟩ := hβ G hG π ρ hX hY
  exact ⟨_, (ZFSet.relMap_mem_substructure _).2 hρ', hφ'⟩

end Ground

end TauCeti.Forcing.CodedPreorder
