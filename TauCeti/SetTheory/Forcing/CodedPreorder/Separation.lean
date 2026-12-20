/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Truth

/-!
# Separation in the generic extension

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and `G` a filter
of conditions generic over `M`. This file proves that the extension `M[G]`, the valuations at `G`
of the ground names (`TauCeti.Forcing.CodedPreorder.groundNames`), satisfies every instance of the
Separation schema (`TauCeti.Forcing.CodedPreorder.realize_separation_extension`).

The subset of a set `σ[G]` of the extension cut out by a formula `φ` with parameters `τ[G]` is the
valuation of the *separation name*
`{⟨π, p⟩ | ⟨π, q⟩ ∈ σ for some condition q ≥ p, and p ⊩ φ(π, τ)}`.
For a general predicate `Φ` between a set `π` and a condition `p` in place of forcing, the name
code with these pairs is `TauCeti.Forcing.CodedPreorder.sepCode`. It is a name code when `σ` is
one, and its valuation at any set `G` of conditions consists of the valuations of the `π` with
`⟨π, q⟩ ∈ σ` for some `q`, and some `p ∈ G` below `q` with `Φ π p`. When `Φ` is definable over `M`
it is an element of `M`, by Separation in `M`; for forcing this is the definability of forcing over
the ground (`TauCeti.Forcing.CodedPreorder.definable_forces_sumElim`). For a filter generic over
`M`, the truth lemma (`TauCeti.Forcing.CodedPreorder.realize_toExtension_iff_exists_forces`)
identifies the valuation with the elements of `σ[G]` satisfying `φ` in `M[G]`
(`TauCeti.Forcing.CodedPreorder.mk_val_decodeName_sepCode_forces`). No Choice is needed in `M`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.sepCode`: the name code of the pairs `⟨π, p⟩` with `⟨π, q⟩ ∈ x`,
  `p ≤ q` and `Φ π p`.
* `TauCeti.Forcing.CodedPreorder.mem_sepCode`, `TauCeti.Forcing.CodedPreorder.isNameCode_sepCode`,
  `TauCeti.Forcing.CodedPreorder.sepCode_mem`,
  `TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_sepCode`: its elements, that it is a name
  code, that it belongs to the ground for a definable `Φ`, and its valuations.
* `TauCeti.Forcing.CodedPreorder.exists_mem_extension_forall_mem_iff`: the section over a filter
  `G` of a set of `M`, `{z | ⟨p, z⟩ ∈ X for some p ∈ G}`, lies in `M[G]`, as the valuation of a
  separation name.
* `TauCeti.Forcing.CodedPreorder.mk_val_decodeName_sepCode_forces`: the valuation equation of the
  separation name at a filter generic over the ground.
* `TauCeti.Forcing.CodedPreorder.realize_separation_extension`: the generic extension satisfies
  the Separation schema.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §4 (the name `{⟨π, p⟩ | π ∈ dom σ, p ⊩ π ∈ σ ∧ φ(π, τ)}` witnessing Separation in
  `M[G]`, whose membership in `M` is the definability of forcing). The name used here is a variant:
  asking `p` to lie below the condition of a pair `⟨π, q⟩ ∈ σ` replaces forcing `π ∈ σ`.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the Separation
  part of the proof of the Generic Model Theorem (Theorem 14.5), that the generic extension
  satisfies ZF.
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet Order

variable {M : ZFSet.{u}} {P : CodedPreorder M} {x z : ZFSet.{u}}
  {Φ : ZFSet.{u} → P.Cond → Prop}

/-! ### The separation name of a predicate -/

variable (P) in
/-- The **separation name** of a name code `x` by a predicate `Φ` between sets and conditions: the
set of pairs `⟨π, p⟩` of a set `π` and a condition `p` such that `x` contains a pair `⟨π, q⟩` with
`p ≤ q` and `Φ π p`. -/
noncomputable def sepCode (x : ZFSet.{u}) (Φ : ZFSet.{u} → P.Cond → Prop) : ZFSet.{u} :=
  (prod (⋃₀ ⋃₀ x) (P.carrier : ZFSet.{u})).sep fun w ↦
    ∃ π, ∃ p q : P.Cond, w = pair π p.val ∧ pair π q.val ∈ x ∧ p ≤ q ∧ Φ π p

/-- The elements of the separation name of `x` by `Φ` are the pairs `⟨π, p⟩` with `⟨π, q⟩ ∈ x`,
`p ≤ q` and `Φ π p`. -/
theorem mem_sepCode {w : ZFSet.{u}} : w ∈ P.sepCode x Φ ↔
    ∃ π, ∃ p q : P.Cond, w = pair π p.val ∧ pair π q.val ∈ x ∧ p ≤ q ∧ Φ π p := by
  rw [sepCode, mem_sep, and_iff_right_iff_imp]
  rintro ⟨π, p, q, rfl, hπ, -, -⟩
  -- The first entry `π` of the pair `⟨π, q⟩ ∈ x` lies in `{π} ∈ ⟨π, q⟩`.
  exact mem_prod.2 ⟨π, mem_sUnion_of_mem (mem_singleton.2 rfl)
    (mem_sUnion_of_mem (singleton_mem_pair π q.val) hπ), p.val, p.mem_carrier, rfl⟩

/-- A pair `⟨π, p⟩` with `p` a condition belongs to the separation name of `x` by `Φ` exactly when
`⟨π, q⟩ ∈ x` for some condition `q ≥ p`, and `Φ π p`. -/
@[simp]
theorem pair_mem_sepCode {π : ZFSet.{u}} {p : P.Cond} :
    pair π p.val ∈ P.sepCode x Φ ↔ (∃ q : P.Cond, pair π q.val ∈ x ∧ p ≤ q) ∧ Φ π p := by
  rw [mem_sepCode]
  constructor
  · rintro ⟨π', p', q, he, hπ, hpq, hΦ⟩
    obtain ⟨rfl, hp⟩ := pair_inj.1 he
    obtain rfl : p = p' := Cond.ext hp
    exact ⟨⟨q, hπ, hpq⟩, hΦ⟩
  · rintro ⟨⟨q, hπ, hpq⟩, hΦ⟩
    exact ⟨π, p, q, rfl, hπ, hpq, hΦ⟩

/-- The separation name of a name code is a name code. -/
theorem isNameCode_sepCode (hx : P.IsNameCode x) : P.IsNameCode (P.sepCode x Φ) := by
  refine isNameCode_iff.2 fun w hw ↦ ?_
  obtain ⟨π, p, q, rfl, hπ, -, -⟩ := mem_sepCode.1 hw
  exact ⟨π, p.val, p.mem_carrier, rfl, (hx.of_pair_mem hπ).1⟩

/-- **Valuations of a separation name.** A set belongs to the valuation at `G` of the separation
name of `x` by `Φ` exactly when it is the valuation of the name coded by `π`, for some pairs
`⟨π, q⟩ ∈ x` and `p ∈ G` with `p ≤ q` and `Φ π p`. -/
theorem mem_mk_val_decodeName_sepCode {G : Set P.Cond} :
    z ∈ ZFSet.mk ((P.decodeName (P.sepCode x Φ)).val G) ↔
      ∃ π, ∃ p ∈ G, (∃ q : P.Cond, pair π q.val ∈ x ∧ p ≤ q) ∧ Φ π p ∧
        z = ZFSet.mk ((P.decodeName π).val G) := by
  simp only [mem_mk_val_decodeName_iff, pair_mem_sepCode, and_assoc]

/-- **The separation name of a definable predicate lies in the ground.** Over a transitive model
`M` of ZF, the separation name of an element `x` of `M` by a predicate `Φ` is an element of `M`, as
soon as `Φ`, between a condition and an element of `M`, is definable over `M`. -/
theorem sepCode_mem (hM : M.IsTransitive) [M ⊨ Theory.zf] (hx : x ∈ M)
    (hΦ : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Φ (v 1) ⟨v 0, hc⟩}) :
    P.sepCode x Φ ∈ M := by
  -- The entries of the tuples below are the element `w`, the parameter `x`, and `π`, `p` and `q`.
  have hΦ' : (Set.univ : Set M).Definable Language.set
      {w : (((Fin 1 ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit → M |
        ∃ hc : (w (Sum.inl (Sum.inr ())) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          Φ (w (Sum.inl (Sum.inl (Sum.inr ())))) ⟨_, hc⟩} := by
    simpa using hΦ.preimage_comp ![Sum.inl (Sum.inr ()), Sum.inl (Sum.inl (Sum.inr ()))]
  have h : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∃ π p q : M,
      (v 0 : ZFSet.{u}) = pair (π : ZFSet.{u}) p ∧ pair (π : ZFSet.{u}) q ∈ x ∧
        pair (p : ZFSet.{u}) q ∈ (P.rel : ZFSet.{u}) ∧
        ∃ hc : (p : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Φ π ⟨p, hc⟩} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 1 → M) (X : M) ↦
      ∃ π p q : M, (v 0 : ZFSet.{u}) = pair (π : ZFSet.{u}) p ∧
        pair (π : ZFSet.{u}) q ∈ (X : ZFSet.{u}) ∧ pair (p : ZFSet.{u}) q ∈ (P.rel : ZFSet.{u}) ∧
        ∃ hc : (p : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Φ π ⟨p, hc⟩)
      (Set.Definable.ofPred_exists (L := Language.set) <|
        Set.Definable.ofPred_exists (L := Language.set) <|
        Set.Definable.ofPred_exists (L := Language.set) <|
        (hM.definable_eq_pair _ _ _ _).inter <| (hM.definable_pair_mem _ _ _ _).inter <|
        (P.definable_pair_mem_rel hM _ _).inter hΦ')
      (Set.mem_univ ⟨x, hx⟩)
  refine hM.sep_mem_of_definable ?_ (hM.prod_mem (hM.sUnion_mem (hM.sUnion_mem hx)) P.carrier.prop)
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, p, q, he, hπ, hpq, hΦ⟩
    have hπM : π ∈ M := hM.mem_of_pair_mem_left (hM.mem_trans hπ hx)
    exact ⟨⟨π, hπM⟩, ⟨p.val, p.val_mem hM⟩, ⟨q.val, q.val_mem hM⟩, he, hπ, Cond.le_def.1 hpq,
      p.mem_carrier, hΦ⟩
  · rintro ⟨π, p, q, he, hπ, hpq, hc, hΦ⟩
    exact ⟨π, ⟨p, hc⟩, ⟨q, (P.mem_carrier_of_pair_mem_rel hpq).2⟩, he, hπ, Cond.le_def.2 hpq, hΦ⟩

/-! ### Sections of ground sets in the extension -/

section Section

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **Sections of ground sets lie in the extension.** Let `P` be a preorder coded in a transitive
model `M` of ZF, `G` a filter of conditions and `X` an element of `M`, a set of ordered pairs. The
section `{z | ⟨p, z⟩ ∈ X for some p ∈ G}` of `X` over `G` belongs to the extension `M[G]`: it is the
valuation at `G` of the ground name of the pairs `⟨c, p⟩` with `⟨r, z⟩ ∈ X` and `p ≤ r`, where
`c` codes the canonical name of `z`. -/
theorem exists_mem_extension_forall_mem_iff (G : PFilter P.Cond)
    {X : ZFSet.{u}} (hX : X ∈ M) :
    ∃ Y ∈ PName.extension P.groundNames (G : Set P.Cond),
      ∀ z, z ∈ Y ↔ ∃ p ∈ G, pair p.val z ∈ X := by
  obtain ⟨o, ho⟩ := G.nonempty
  have hoM := o.val_mem hM
  -- The second entries of the pairs in `X` lie in `⋃₀ ⋃₀ X`, whose check code is the name to
  -- separate.
  have hx : checkCode o.val (⋃₀ ⋃₀ X) ∈ M :=
    checkCode_mem hM hoM (hM.sUnion_mem (hM.sUnion_mem hX))
  have hcheck : (Set.univ : Set M).Definable Language.set {w : (Fin 2 ⊕ Unit) ⊕ Unit → M |
      (w (Sum.inl (Sum.inl 1)) : ZFSet.{u}) = checkCode o.val (w (Sum.inl (Sum.inr ())))} := by
    simpa using (definable_eq_checkCode hM hoM).preimage_comp
      ![Sum.inl (Sum.inr ()), Sum.inl (Sum.inl 1)]
  have hΦ : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧ ∃ z r : M,
        (v 1 : ZFSet.{u}) = checkCode o.val z ∧ pair (v 0 : ZFSet.{u}) r ∈ (P.rel : ZFSet.{u}) ∧
          pair (r : ZFSet.{u}) z ∈ X} :=
    (P.definable_mem_carrier 0).inter <| Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <| hcheck.inter <|
      (P.definable_pair_mem_rel hM _ _).inter (hM.definable_pair_mem_const hX _ _)
  have hcode := sepCode_mem hM hx (Φ := fun π p ↦ ∃ z r, π = checkCode o.val z ∧
    pair p.val r ∈ (P.rel : ZFSet.{u}) ∧ pair r z ∈ X) (by
    convert hΦ using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hc, z, r, he, hr, hrz⟩
      have hrzM := hM.mem_trans hrz hX
      exact ⟨hc, ⟨z, hM.mem_of_pair_mem_right hrzM⟩, ⟨r, hM.mem_of_pair_mem_left hrzM⟩, he, hr,
        hrz⟩
    · rintro ⟨hc, z, r, he, hr, hrz⟩
      exact ⟨hc, z, r, he, hr, hrz⟩)
  have hname := decodeName_mem_groundNames hcode
    (isNameCode_sepCode (isNameCode_checkCode o.mem_carrier _))
  refine ⟨_, PName.mem_extension_iff.2 ⟨_, hname, rfl⟩, fun z ↦ ?_⟩
  rw [mem_mk_val_decodeName_sepCode]
  constructor
  · rintro ⟨π, p, hp, -, ⟨w, r, rfl, hpr, hrw⟩, rfl⟩
    rw [mk_val_decodeName_checkCode ho]
    exact ⟨⟨r, (P.mem_carrier_of_pair_mem_rel hpr).2⟩, G.mem_of_le (Cond.le_def.2 hpr) hp, hrw⟩
  · rintro ⟨p, hp, hpz⟩
    obtain ⟨s, hs, hsp, hso⟩ := G.directed p hp o ho
    refine ⟨checkCode o.val z, s, hs, ⟨o, mem_checkCode.2 ⟨z, ?_, rfl⟩, hso⟩,
      ⟨z, p.val, rfl, Cond.le_def.1 hsp, hpz⟩, (mk_val_decodeName_checkCode ho z).symm⟩
    exact mem_sUnion_of_mem (mem_pair.2 (.inr rfl)) (mem_sUnion_of_mem (pair_mem_pair _ _) hpz)

end Section

/-! ### Separation in the generic extension -/

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf] {α : Type*} [Finite α]
include hM

/-- The truth lemma at a formula with parameters and one further variable, assigned the ground
names `v` and `τ`. -/
private theorem realize_toExtension_sumElim_iff {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (φ : Language.set.Formula (α ⊕ Fin 1))
    (v : α → P.groundNames) (τ : P.groundNames) :
    φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v)
        ![PName.toExtension (G : Set P.Cond) τ]) ↔
      ∃ p ∈ G, PName.Forces P.groundNames φ (Sum.elim v ![τ]) Fin.elim0 p := by
  have h : PName.toExtension (G : Set P.Cond) ∘ Sum.elim v ![τ] = Sum.elim
      (PName.toExtension (G : Set P.Cond) ∘ v) ![PName.toExtension (G : Set P.Cond) τ] := by
    rw [Sum.comp_elim]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [← realize_toExtension_iff_exists_forces hM hG, h, Formula.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- Forcing of a formula with parameters assigned the ground names `v`, as a relation between a
condition and the code of the name assigned to the further variable, is definable over the
ground. -/
private theorem definable_forces_sepCode (φ : Language.set.Formula (α ⊕ Fin 1))
    (v : α → P.groundNames) :
    (Set.univ : Set M).Definable Language.set {w : Fin 2 → M |
      ∃ hc : (w 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), ∃ τ : P.groundNames,
        (P.IsNameCode (w 1) ∧ P.decodeName (w 1) = τ) ∧
          PName.Forces P.groundNames φ (Sum.elim v ![τ]) Fin.elim0 ⟨w 0, hc⟩} := by
  -- `convert` yields an `↔` of the two definability statements here rather than an equation of
  -- the sets, so the sets are compared directly with `Set.ext`.
  refine (congrArg _ (Set.ext fun w ↦ ?_)).mpr <|
    (definable_forces_sumElim (P := P) hM φ v).preimage_comp
      (fun j : Option (Fin 1) ↦ j.elim 0 fun _ ↦ 1)
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Option.elim_none,
    Option.elim_some]
  refine exists_congr fun hc ↦ ⟨fun ⟨τ, hτ, hF⟩ ↦ ⟨![τ], Fin.forall_fin_one.2 hτ, hF⟩, ?_⟩
  rintro ⟨τ, hτ, hF⟩
  refine ⟨τ 0, hτ 0, ?_⟩
  convert hF using 2
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- **The valuation equation of the separation name.** Let `M` be a transitive model of ZF, `P` a
preorder coded in `M`, and `G` a filter generic over `M`. Let `x ∈ M` be a name code and `φ` a
formula of set theory with one distinguished variable and parameters indexed by a finite type,
assigned ground names `v`. Take the separation name of `x` by the predicate saying that `π` is a
name code and the condition `p` forces `φ` at `v` and the ground name coded by `π`, the
quantifiers ranging over the ground names. Its valuation at `G` consists of the elements `z` of
the valuation of the name coded by `x` such that `φ(z)` holds in the extension `M[G]` at the
valuations of `v`. -/
theorem mk_val_decodeName_sepCode_forces {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (hxM : x ∈ M) (hx : P.IsNameCode x)
    (φ : Language.set.Formula (α ⊕ Fin 1)) (v : α → P.groundNames) :
    ZFSet.mk ((P.decodeName (P.sepCode x fun π p ↦ ∃ τ : P.groundNames,
        (P.IsNameCode π ∧ P.decodeName π = τ) ∧
          PName.Forces P.groundNames φ (Sum.elim v ![τ]) Fin.elim0 p)).val G) =
      (ZFSet.mk ((P.decodeName x).val G)).sep fun z ↦
        ∃ hz : z ∈ PName.extension P.groundNames G,
          φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v) ![⟨z, hz⟩]) := by
  ext z
  rw [mem_mk_val_decodeName_sepCode, mem_sep, mem_mk_val_decodeName_iff]
  constructor
  · rintro ⟨π, p, hp, ⟨q, hπ, hpq⟩, ⟨τ, ⟨-, hτ⟩, hF⟩, rfl⟩
    refine ⟨⟨π, q, G.mem_of_le hpq hp, hπ, rfl⟩, PName.mem_extension_iff.2 ⟨τ, τ.prop, by rw [hτ]⟩,
      ?_⟩
    convert (realize_toExtension_sumElim_iff hM hG φ v τ).2 ⟨p, hp, hF⟩
    rw [PName.coe_toExtension, hτ]
  · rintro ⟨⟨π, q, hq, hπ, rfl⟩, hz, hφ⟩
    -- The name coded by `π` is a ground name, and some condition of `G` below `q` forces `φ` of it.
    have hπM : π ∈ M := hM.mem_of_pair_mem_left (hM.mem_trans hπ hxM)
    have hπ' : P.IsNameCode π := (hx.of_pair_mem hπ).1
    let τ : P.groundNames := ⟨P.decodeName π, decodeName_mem_groundNames hπM hπ'⟩
    obtain ⟨p, hp, hF⟩ := (realize_toExtension_sumElim_iff hM hG φ v τ).1 <| by
      convert hφ
      exact PName.coe_toExtension ..
    obtain ⟨r, hr, hrp, hrq⟩ := G.directed p hp q hq
    exact ⟨π, r, hr, ⟨q, hπ, hrq⟩, ⟨τ, ⟨hπ', rfl⟩, hF.mono hrp⟩, rfl⟩

/-- **The generic extension satisfies Separation.** Let `M` be a transitive model of ZF, `P` a
preorder coded in `M`, and `G` a filter generic over `M`. The extension `M[G]`, the valuations at
`G` of the ground names, satisfies the instance of the Separation schema for every formula of set
theory whose parameters are indexed by a finite type. -/
theorem realize_separation_extension {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets)
    (φ : Language.set.Formula (α ⊕ Fin 1)) :
    PName.extension P.groundNames G ⊨ set.separation φ := by
  rw [set.realize_separation]
  intro w Z
  -- Write the parameters and the set to separate as valuations of ground names.
  obtain ⟨v, rfl⟩ : ∃ v : α → P.groundNames, PName.toExtension (G : Set P.Cond) ∘ v = w :=
    ⟨_, funext fun a ↦ Function.surjInv_eq (PName.toExtension_surjective _) (w a)⟩
  obtain ⟨⟨σ, hσ⟩, rfl⟩ := PName.toExtension_surjective (G : Set P.Cond) Z
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hσ
  refine ⟨PName.toExtension (G : Set P.Cond) ⟨P.decodeName (P.sepCode x fun π p ↦
    ∃ τ : P.groundNames, (P.IsNameCode π ∧ P.decodeName π = τ) ∧
      PName.Forces P.groundNames φ (Sum.elim v ![τ]) Fin.elim0 p),
    decodeName_mem_groundNames (sepCode_mem hM hxM ?_) (isNameCode_sepCode hx)⟩, fun X ↦ ?_⟩
  · exact definable_forces_sepCode hM φ v
  · simp only [ZFSet.relMap_mem_substructure, Matrix.cons_val_zero, Matrix.cons_val_one,
      PName.coe_toExtension, mk_val_decodeName_sepCode_forces hM hG hxM hx, mem_sep]
    exact and_congr_right fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨X.prop, h⟩⟩

end Ground

end TauCeti.Forcing.CodedPreorder
