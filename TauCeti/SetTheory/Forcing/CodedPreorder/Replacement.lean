/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Truth

/-!
# Replacement in the generic extension

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and `G` a filter
of conditions generic over `M`. This file proves that the extension `M[G]`, the valuations at `G`
of the ground names (`TauCeti.Forcing.CodedPreorder.groundNames`), satisfies every instance of the
Replacement schema (`TauCeti.Forcing.CodedPreorder.realize_replacement_extension`).

The proof constructs, in the ground, a name for a set collecting values of a formula `φ` on the
valuation of a ground name `σ` coded by `x`. Consider the relation between a pair `⟨π, p⟩`, of a
set `π` and a condition `p`, and a name code `c ∈ M`, saying that `π` is a name code and `p` forces
`φ` at the names coded by `π` and `c`, with parameters assigned ground names. By the definability of
forcing over the ground (`TauCeti.Forcing.CodedPreorder.definable_forces_sumElim`) this relation
is definable over `M`, so Collection in `M` (`ZFSet.IsTransitive.collection_of_definable`), which
bounds the ranks of witnesses of least rank, gives a set `B ∈ M` of name codes containing such a
`c` for each pair `⟨π, p⟩` with `π` the first entry of a pair in `x` for which one exists in `M`.
The name coded by `B × P` is a ground name, whose valuation at a filter consists of the valuations
of the names coded by the elements of `B`; it is the collecting name of
`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_forall_exists_realize`. If `φ(a, y)` holds
in `M[G]` for an element `a = π[G]` of `σ[G]`, with `⟨π, q⟩ ∈ x`, then by the truth lemma some
`p ∈ G` forces `φ` at `π` and a ground name of `y`, so `B` contains a code `c` with `p ⊩ φ(π, c)`,
and the truth lemma again gives `φ(a, c[G])` in `M[G]`.

The collecting name does not depend on `G`, and the uniqueness of the value of `φ`, assumed by the
Replacement schema, is not used: the extension satisfies the corresponding instance of Collection.
No Choice is needed in `M`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_forall_exists_realize`: a ground name
  whose valuation at every filter generic over the ground collects values of a formula on the
  valuation of a ground name.
* `TauCeti.Forcing.CodedPreorder.realize_replacement_extension`: the generic extension satisfies
  the Replacement schema.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §4 (Replacement in `M[G]`: Collection in `M`, applied to the names `π ∈ dom σ` and
  the conditions, bounds the ranks of names forced to be values of the formula).
* Asaf Karagila, *Forcing and Symmetric Extensions*, lecture notes, version of 24 August 2026,
  §2.2, the Replacement argument in the proof of Theorem 2.22.
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet Order

variable {M : ZFSet.{u}} {P : CodedPreorder M} {σ : PName.{u + 1, u} P.Cond}

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf] {α : Type*} [Finite α]
include hM

/-- The relation between a pair `⟨π, p⟩` and a set `c` saying that `p` is a condition forcing a
formula `φ` at the ground names coded by `π` and `c`, with parameters assigned the ground names
`v`, is definable over the ground. -/
private theorem definable_exists_eq_pair_forces (φ : Language.set.Formula (α ⊕ Fin 2))
    (v : α → P.groundNames) :
    (Set.univ : Set M).Definable Language.set {u : Fin 2 → M | ∃ π p : M,
      (u 0 : ZFSet.{u}) = pair (π : ZFSet.{u}) p ∧
        ∃ (hc : (p : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (τ : Fin 2 → P.groundNames),
          (P.IsNameCode π ∧ P.decodeName π = τ 0) ∧
            (P.IsNameCode (u 1) ∧ P.decodeName (u 1) = τ 1) ∧
              PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 ⟨p, hc⟩} := by
  -- Forcing, as a relation between three entries `π`, `p` and `c`.
  have hT : (Set.univ : Set M).Definable Language.set {w : Fin 3 → M |
      ∃ (hc : (w 1 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (τ : Fin 2 → P.groundNames),
        (P.IsNameCode (w 0) ∧ P.decodeName (w 0) = τ 0) ∧
          (P.IsNameCode (w 2) ∧ P.decodeName (w 2) = τ 1) ∧
            PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 ⟨w 1, hc⟩} := by
    refine (congrArg _ (Set.ext fun w ↦ ?_)).mpr <|
      (definable_forces_sumElim hM φ v).preimage_comp (fun j : Option (Fin 2) ↦ j.elim 1 ![0, 2])
    simp [Fin.forall_fin_two, and_assoc]
  -- The entries of the tuples below are `u 0`, `u 1`, `π` and `p`.
  have h := (hM.definable_eq_pair Set.univ (Sum.inl (Sum.inr ())) (Sum.inr ())
    (Sum.inl (Sum.inl 0) : (Fin 2 ⊕ Unit) ⊕ Unit)).inter
      (hT.preimage_comp ![Sum.inl (Sum.inr ()), Sum.inr (), Sum.inl (Sum.inl 1)])
  refine Set.Definable.ofPred_exists (L := Language.set) <|
    Set.Definable.ofPred_exists (L := Language.set) <| (congrArg _ (Set.ext fun w ↦ ?_)).mpr h
  -- The two sets agree after unfolding the intersection, the preimage and the compositions.
  exact Iff.rfl

/-- **A collecting name.** Let `M` be a transitive model of ZF, `P` a preorder coded in `M`, `σ` a
ground name, and `φ` a formula of set theory with two distinguished variables and parameters
indexed by a finite type, assigned ground names `v`. Some ground name `ρ` has the following
property for every filter `G` generic over `M`: whenever `φ(X, Y)` holds in the extension `M[G]`
at the valuations of `v`, for some `X` in the valuation of `σ` and some `Y`, then `φ(X, Y')` holds
for some `Y'` in the valuation of `ρ`. -/
theorem exists_mem_groundNames_forall_exists_realize (hσ : σ ∈ P.groundNames)
    (φ : Language.set.Formula (α ⊕ Fin 2)) (v : α → P.groundNames) :
    ∃ ρ ∈ P.groundNames, ∀ G : PFilter P.Cond, G.IsGeneric P.codedDenseSets →
      ∀ X Y : PName.extension P.groundNames (G : Set P.Cond),
        (X : ZFSet.{u}) ∈ ZFSet.mk (σ.val G) →
        φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v) ![X, Y]) →
        ∃ Y' : PName.extension P.groundNames (G : Set P.Cond),
          (Y' : ZFSet.{u}) ∈ ZFSet.mk (ρ.val G) ∧
            φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v) ![X, Y']) := by
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hσ
  -- Collection in `M` gives a set `B ∈ M` of name codes containing, for each pair `⟨π, p⟩` of a
  -- set `π ∈ ⋃₀ ⋃₀ x` and a condition, a code forced by `p` to be a value of `φ` at `π`, if any.
  obtain ⟨B, hBM, hB, hcol⟩ := hM.collection_of_definable (R := fun a c ↦ ∃ π p : M,
      a = pair (π : ZFSet.{u}) p ∧
        ∃ (hc : (p : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (τ : Fin 2 → P.groundNames),
          (P.IsNameCode π ∧ P.decodeName π = τ 0) ∧ (P.IsNameCode c ∧ P.decodeName c = τ 1) ∧
            PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 ⟨p, hc⟩)
    (definable_exists_eq_pair_forces hM φ v)
    (hM.prod_mem (hM.sUnion_mem (hM.sUnion_mem hxM)) P.carrier.prop)
  have hBc : P.IsNameCode (prod B P.carrier) := isNameCode_iff.2 fun z hz ↦ by
    obtain ⟨c, hc, p, hp, rfl⟩ := mem_prod.1 hz
    obtain ⟨-, -, -, -, -, -, -, -, ⟨hcc, -⟩, -⟩ := hB c hc
    exact ⟨c, p, hp, rfl, hcc⟩
  refine ⟨_, decodeName_mem_groundNames (hM.prod_mem hBM P.carrier.prop) hBc,
    fun G hG X Y hX hφ ↦ ?_⟩
  have hiff (π τ : P.groundNames) : φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v)
      ![PName.toExtension _ π, PName.toExtension _ τ]) ↔
        ∃ p ∈ G, PName.Forces P.groundNames φ (Sum.elim v ![π, τ]) Fin.elim0 p := by
    -- `FinVec.map f ![a, b]` unfolds to `![f a, f b]`, the intended use of `FinVec.map_eq`.
    rw [← formula_realize_toExtension_iff_exists_forces hM hG, Sum.comp_elim, ← FinVec.map_eq]
    rfl
  -- `X` is the valuation of the name coded by `π`, for a pair `⟨π, q⟩ ∈ x`, and some `p ∈ G`
  -- forces `φ` at that name and a name of `Y`, coded by `c`.
  obtain ⟨π, q, -, hπ, hXπ⟩ := mem_mk_val_decodeName_iff.1 hX
  have hπM : π ∈ M := hM.mem_of_pair_mem_left (hM.mem_trans hπ hxM)
  have hπc : P.IsNameCode π := (hx.of_pair_mem hπ).1
  obtain rfl : X = PName.toExtension _ ⟨_, decodeName_mem_groundNames hπM hπc⟩ :=
    Subtype.ext (by rw [PName.coe_toExtension]; exact hXπ)
  obtain ⟨τ, rfl⟩ := PName.toExtension_surjective _ Y
  obtain ⟨c, hcM, hc, hcτ⟩ := mem_groundNames_iff.1 τ.prop
  obtain ⟨p, hp, hF⟩ := (hiff _ τ).1 hφ
  -- So `B` contains a code `c'` of a name forced by `p` to be a value of `φ` at `π`.
  obtain ⟨c', hc'B, π', p', he, hp', τ', ⟨-, hπ'⟩, ⟨-, hc'τ⟩, hF'⟩ := hcol (pair π p.val)
    (pair_mem_prod.2 ⟨mem_sUnion_of_mem (mem_singleton.2 rfl)
      (mem_sUnion_of_mem (singleton_mem_pair π q.val) hπ), p.mem_carrier⟩)
    ⟨c, hcM, ⟨π, hπM⟩, ⟨p.val, p.val_mem hM⟩, rfl, p.mem_carrier, _, ⟨hπc, rfl⟩, ⟨hc, hcτ⟩, hF⟩
  obtain ⟨rfl, hpp⟩ := pair_inj.1 he
  obtain rfl : p = ⟨p', hp'⟩ := Cond.ext hpp
  have hτ' : τ' = ![⟨_, decodeName_mem_groundNames hπM hπc⟩, τ' 1] := funext fun i ↦
    match i with
    | 0 => Subtype.ext hπ'.symm
    | 1 => rfl
  exact ⟨PName.toExtension _ (τ' 1), mem_mk_val_decodeName_iff.2
    ⟨c', _, hp, pair_mem_prod.2 ⟨hc'B, hp'⟩, by rw [hc'τ, PName.coe_toExtension]⟩,
    (hiff _ _).2 ⟨_, hp, hτ' ▸ hF'⟩⟩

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
  obtain ⟨⟨σ, hσ⟩, rfl⟩ := PName.toExtension_surjective (G : Set P.Cond) A
  obtain ⟨ρ, hρ, h⟩ := exists_mem_groundNames_forall_exists_realize hM hσ φ v
  refine ⟨PName.toExtension (G : Set P.Cond) ⟨ρ, hρ⟩, fun X hX ↦ ?_⟩
  obtain ⟨Y, hY, -⟩ := hA X hX
  simp only [ZFSet.relMap_mem_substructure, Matrix.cons_val_zero, Matrix.cons_val_one,
    PName.coe_toExtension] at hX ⊢
  obtain ⟨Y', hY', hφ⟩ := h G hG X Y hX hY
  exact ⟨Y', hY', hφ⟩

end Ground

end TauCeti.Forcing.CodedPreorder
