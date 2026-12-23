/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Separation

/-!
# Power Set in the generic extension

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and `G` a filter
of conditions generic over `M`. This file proves that the extension `M[G]`, the valuations at `G`
of the ground names (`TauCeti.Forcing.CodedPreorder.groundNames`), satisfies the Power Set Axiom
(`TauCeti.Forcing.CodedPreorder.realize_powerSet_extension`), and constructs for each ground name
`τ` a ground name whose valuation is the power set of `τ[G]` computed in `M[G]`
(`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_powerset`).

Every subset of `τ[G]` in `M[G]` is the valuation of a ground name drawn from a set of candidate
names in the ground. For a code `x` of `τ`, let `b` be the separation name of `x` by the true
predicate: the pairs `⟨π, p⟩` with `⟨π, q⟩ ∈ x` and `p ≤ q`. If a subset of `τ[G]` is the
valuation of a ground name `μ`, it is also the valuation of the separation name of `x` by forcing
`π ∈ μ`, which lies in `M` by the definability of forcing and is contained in `b`. The candidate
names are therefore the elements of `M ∩ 𝒫(b)`, a set of `M` by Power Set in `M`, and the
*power code* `TauCeti.Forcing.CodedPreorder.powerCode x`, the product of `M ∩ 𝒫(b)` with the set of
conditions, codes a ground name whose valuation at a nonempty `G` consists of the valuations of
these candidates. That valuation contains every subset of `τ[G]` in `M[G]`; it can contain other
sets, since a candidate `σ ⊆ b` need not have valuation inside `τ[G]`. Separating it by the formula
`σ ⊆ τ` gives a ground name whose valuation is exactly the power set of `τ[G]` in `M[G]`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.powerCode`: the power code of a set `x`.
* `TauCeti.Forcing.CodedPreorder.pair_mem_powerCode`,
  `TauCeti.Forcing.CodedPreorder.isNameCode_powerCode`,
  `TauCeti.Forcing.CodedPreorder.powerCode_mem`,
  `TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_powerCode`: its elements, that it is a name
  code, that it belongs to a transitive model of ZF containing `x`, and its valuations.
* `TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_powerCode_of_subset`: every subset of
  `τ[G]` in the extension belongs to the valuation of the power name.
* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_powerset`: the power set of
  `τ[G]` in the extension is the valuation of a ground name, the same for every generic `G`.
* `TauCeti.Forcing.CodedPreorder.realize_powerSet_extension`: the generic extension satisfies the
  Power Set Axiom.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §4 (the name `S × {1}`, for `S` the set of names in `M` contained in
  `dom(σ) × P`, witnessing Power Set in `M[G]`, each subset of `σ[G]` being the valuation of such a
  name by the definability of forcing). The candidate names used here are contained in the
  separation name of `σ` by the true predicate instead of in `dom(σ) × P`, and every condition is
  used in place of the weakest condition `1`.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the Power Set
  part of the proof of the Generic Model Theorem (Theorem 14.5).
* Asaf Karagila, *Forcing and Symmetric Extensions*, version of 24 August 2026, Theorem 2.22, the
  Power Set part of its proof.
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet Order

variable {M : ZFSet.{u}} {P : CodedPreorder M} {x : ZFSet.{u}}

/-! ### The power name -/

variable (P) in
/-- The *power code* of a set `x`: the set of pairs `⟨σ, p⟩` of an element `σ` of `M` contained in
the separation name of `x` by the true predicate, and a condition `p`. When `x` codes a ground name
`τ`, the valuation of the name it codes contains every subset of `τ[G]` in the generic extension
(`TauCeti.Forcing.CodedPreorder.mem_mk_val_decodeName_powerCode_of_subset`). -/
noncomputable def powerCode (x : ZFSet.{u}) : ZFSet.{u} :=
  prod (M ∩ powerset (P.sepCode x fun _ _ ↦ True)) P.carrier

/-- The elements of the power code of `x` are the pairs `⟨σ, p⟩` of an element `σ` of `M`
contained in the separation name of `x` by the true predicate, and a condition `p`. -/
theorem mem_powerCode {w : ZFSet.{u}} : w ∈ P.powerCode x ↔
    ∃ σ ∈ M, σ ⊆ P.sepCode x (fun _ _ ↦ True) ∧ ∃ p : P.Cond, w = pair σ p.val := by
  simp only [powerCode, mem_prod, mem_inter, mem_powerset, Cond.exists_mem_carrier_iff, and_assoc]

/-- A pair `⟨σ, p⟩` with `p` a condition belongs to the power code of `x` exactly when `σ` is an
element of `M` contained in the separation name of `x` by the true predicate. -/
@[simp]
theorem pair_mem_powerCode {σ : ZFSet.{u}} {p : P.Cond} :
    pair σ p.val ∈ P.powerCode x ↔ σ ∈ M ∧ σ ⊆ P.sepCode x fun _ _ ↦ True := by
  simp [powerCode, p.mem_carrier]

/-- The power code of a name code is a name code. -/
theorem isNameCode_powerCode (hx : P.IsNameCode x) : P.IsNameCode (P.powerCode x) := by
  refine isNameCode_iff.2 fun w hw ↦ ?_
  obtain ⟨σ, -, hσ, p, rfl⟩ := mem_powerCode.1 hw
  exact ⟨σ, p.val, p.mem_carrier, rfl, (isNameCode_sepCode hx).mono hσ⟩

/-- **Valuations of the power name.** At a nonempty set `G` of conditions, a set belongs to the
valuation of the name coded by the power code of `x` exactly when it is the valuation of the name
coded by an element `σ` of `M` contained in the separation name of `x` by the true predicate. -/
theorem mem_mk_val_decodeName_powerCode {G : Set P.Cond} (hG : G.Nonempty) {z : ZFSet.{u}} :
    z ∈ ZFSet.mk ((P.decodeName (P.powerCode x)).val G) ↔
      ∃ σ ∈ M, σ ⊆ P.sepCode x (fun _ _ ↦ True) ∧ z = ZFSet.mk ((P.decodeName σ).val G) := by
  simp only [mem_mk_val_decodeName_iff, pair_mem_powerCode]
  constructor
  · rintro ⟨σ, -, -, ⟨hσM, hσ⟩, rfl⟩
    exact ⟨σ, hσM, hσ, rfl⟩
  · rintro ⟨σ, hσM, hσ, rfl⟩
    obtain ⟨q, hq⟩ := hG
    exact ⟨σ, q, hq, ⟨hσM, hσ⟩, rfl⟩

/-- **The power code in a transitive model of ZF.** The power code of an element of a transitive
model `M` of ZF is an element of `M`. -/
theorem powerCode_mem (hM : M.IsTransitive) [M ⊨ Theory.zf] (hxM : x ∈ M) :
    P.powerCode x ∈ M := by
  refine hM.prod_mem (hM.inter_powerset_mem (sepCode_mem hM hxM ?_)) P.carrier.prop
  simpa using P.definable_mem_carrier (0 : Fin 2)

/-! ### Power Set in the generic extension -/

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf] {G : PFilter P.Cond}
  (hG : G.IsGeneric P.codedDenseSets)
include hM hG

/-- The formula `x ∈ a` of set theory, for the distinguished variable `x` and the parameter `a`. -/
private abbrev memFormula : Language.set.Formula (Fin 1 ⊕ Fin 1) :=
  mem.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))

omit hM hG in
private theorem realize_memFormula {S : Language.set.Substructure ZFSet.{u}} (v : Fin 1 → S)
    (z : S) : memFormula.Realize (Sum.elim v ![z]) ↔ (z : ZFSet.{u}) ∈ (v 0 : ZFSet.{u}) := by
  simp [memFormula]

/-- The formula `x ⊆ a` of set theory, for the distinguished variable `x` and the parameter `a`. -/
private abbrev subsetFormula : Language.set.Formula (Fin 1 ⊕ Fin 1) :=
  ∀' (mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inr 0))) ⟹
    mem.boundedFormula₂ &0 (Term.var (Sum.inl (Sum.inl 0))))

omit hM hG in
private theorem realize_subsetFormula {S : Language.set.Substructure ZFSet.{u}} (v : Fin 1 → S)
    (z : S) : subsetFormula.Realize (Sum.elim v ![z]) ↔
      ∀ w : S, (w : ZFSet.{u}) ∈ (z : ZFSet.{u}) → (w : ZFSet.{u}) ∈ (v 0 : ZFSet.{u}) := by
  simp [subsetFormula, Formula.Realize, Matrix.empty_eq (default : Fin 0 → S)]

/-- **Subsets of a ground name are captured by the power name.** Let `M` be a transitive model of
ZF, `P` a preorder coded in `M`, and `G` a filter generic over `M`. For a name code `x ∈ M`, every
element of the extension `M[G]` contained in the valuation of the name coded by `x` belongs to the
valuation of the name coded by the power code of `x`. -/
theorem mem_mk_val_decodeName_powerCode_of_subset (hxM : x ∈ M) (hx : P.IsNameCode x)
    {z : ZFSet.{u}} (hz : z ∈ PName.extension P.groundNames G)
    (hzx : z ⊆ ZFSet.mk ((P.decodeName x).val G)) :
    z ∈ ZFSet.mk ((P.decodeName (P.powerCode x)).val G) := by
  obtain ⟨μ, hμ, rfl⟩ := PName.mem_extension_iff.1 hz
  -- The candidate: the separation name of `x` by forcing `π ∈ μ`.
  set σ := P.sepCode x fun π p ↦ ∃ τ : P.groundNames, (P.IsNameCode π ∧ P.decodeName π = τ) ∧
    PName.Forces P.groundNames memFormula (Sum.elim ![⟨μ, hμ⟩] ![τ]) Fin.elim0 p
  refine (mem_mk_val_decodeName_powerCode G.nonempty).2
    ⟨σ, sepCode_forces_mem hM hxM _ _, fun w hw ↦ ?_, ?_⟩
  · obtain ⟨π, p, q, rfl, hπ, hpq, -⟩ := mem_sepCode.1 hw
    exact mem_sepCode.2 ⟨π, p, q, rfl, hπ, hpq, trivial⟩
  · -- The valuation of `σ` is the intersection of the valuations of `x` and of `μ`.
    rw [mk_val_decodeName_sepCode_forces hM hG hxM hx]
    ext w
    simp only [mem_sep, realize_memFormula, Function.comp_apply, Matrix.cons_val_fin_one,
      PName.coe_toExtension]
    exact ⟨fun hw ↦ ⟨hzx hw, (subnameClosed_groundNames hM).mem_extension_of_mem hz hw, hw⟩,
      fun ⟨_, _, hw⟩ ↦ hw⟩

omit hG in
/-- **The power-set name.** Let `M` be a transitive model of ZF and `P` a preorder coded in `M`.
For every ground name `τ` there is a ground name whose valuation at each filter `G` generic over
`M` is the power set of `τ[G]` computed in the extension `M[G]`: the subsets of `τ[G]` that are
elements of `M[G]`. -/
theorem exists_mem_groundNames_mk_val_eq_powerset {τ : PName.{u + 1, u} P.Cond}
    (hτ : τ ∈ P.groundNames) :
    ∃ ρ ∈ P.groundNames, ∀ G : PFilter P.Cond, G.IsGeneric P.codedDenseSets →
      ZFSet.mk (ρ.val G) =
        (powerset (ZFSet.mk (τ.val G))).sep (· ∈ PName.extension P.groundNames G) := by
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hτ
  -- Separate the power name by the formula `σ ⊆ τ`.
  refine ⟨_, decodeName_mem_groundNames (sepCode_forces_mem hM (powerCode_mem hM hxM)
    subsetFormula ![⟨_, hτ⟩]) (isNameCode_sepCode (isNameCode_powerCode hx)), fun G hG ↦ ?_⟩
  rw [mk_val_decodeName_sepCode_forces hM hG (powerCode_mem hM hxM) (isNameCode_powerCode hx)]
  ext z
  simp only [mem_sep, mem_powerset, realize_subsetFormula, Function.comp_apply,
    Matrix.cons_val_fin_one, PName.coe_toExtension]
  constructor
  · rintro ⟨-, hz, hsub⟩
    exact ⟨fun w hw ↦ hsub ⟨w, (subnameClosed_groundNames hM).mem_extension_of_mem hz hw⟩ hw, hz⟩
  · rintro ⟨hsub, hz⟩
    exact ⟨mem_mk_val_decodeName_powerCode_of_subset hM hG hxM hx hz hsub, hz,
      fun w hw ↦ hsub hw⟩

/-- **The generic extension satisfies Power Set.** Let `M` be a transitive model of ZF, `P` a
preorder coded in `M`, and `G` a filter generic over `M`. The extension `M[G]`, the valuations at
`G` of the ground names, satisfies the Power Set Axiom. -/
theorem realize_powerSet_extension : PName.extension P.groundNames G ⊨ set.powerSet := by
  rw [set.realize_powerSet]
  rintro ⟨_, hy⟩
  obtain ⟨τ, hτ, rfl⟩ := PName.mem_extension_iff.1 hy
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hτ
  refine ⟨⟨_, PName.mem_extension_iff.2 ⟨_, decodeName_mem_groundNames (powerCode_mem hM hxM)
    (isNameCode_powerCode hx), rfl⟩⟩, fun z hz ↦ ?_⟩
  simp only [relMap_mem_substructure, Matrix.cons_val_zero, Matrix.cons_val_one] at hz ⊢
  exact mem_mk_val_decodeName_powerCode_of_subset hM hG hxM hx z.prop fun w hw ↦
    hz ⟨w, (subnameClosed_groundNames hM).mem_extension_of_mem z.prop hw⟩ hw

end Ground

end TauCeti.Forcing.CodedPreorder
