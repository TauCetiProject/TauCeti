/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Forces

/-!
# The two-step iteration of a preorder coded in a ground model

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF. A second
forcing, to be applied after `P`, is given in `M` by `P`-names: a name `Q` for its set of
conditions, a name `≤_Q` for its order, as a set of ordered pairs, and a name `1_Q` for its weakest
condition. This file constructs the **two-step iteration** `P * Q` as a preorder coded in `M`,
following Kunen's presentation.

A `TauCeti.Forcing.CodedPreorder.PreorderName P` records codes in `M` of the three names, such
that every condition of `P` forces `≤_Q` to be reflexive on `Q` and transitive, with `1_Q` a member
of `Q` lying above all of its members (`TauCeti.Forcing.CodedPreorder.preorderTopFormula`). The
forcing relation is that of `TauCeti.Forcing.PName.Forces` over the ground names, so these are
statements about every generic extension of `M` by `P`. The code of `1_Q` is required to occur as a
first entry of a pair in the code of `Q`, so that `⟨p, 1_Q⟩` is a condition of the iteration.

The conditions of `P * Q` are the ordered pairs `⟨p, σ⟩` of a condition `p` of `P` and a first
entry `σ` of a pair in the code of `Q` (`TauCeti.Forcing.CodedPreorder.PreorderName.dom`) such
that `p` forces the name coded by `σ` to belong to `Q`. Bounding the second entries by this
domain makes the conditions a set; the set of these pairs is an element of `M` by Separation,
since forced membership is definable over `M`. The order is
`⟨p', σ'⟩ ≤ ⟨p, σ⟩ ↔ p' ≤ p ∧ p' ⊩ ⟨σ', σ⟩ ∈ ≤_Q`, again an element of `M` by the definability of
forcing (`TauCeti.Forcing.CodedPreorder.definable_forces`). It is a preorder because `≤_Q` is forced
to be reflexive on `Q` and transitive.

The two-step iteration comes with the projection `⟨p, σ⟩ ↦ p` to its first stage, which is
monotone and has the lifting property of a projection
(`TauCeti.Forcing.CodedPreorder.exists_le_iterationFst_eq`), and with the canonical embedding
`p ↦ ⟨p, 1_Q⟩` of the first stage. The conditions below `⟨p, 1_Q⟩` are those whose first entry lies
below `p` (`TauCeti.Forcing.CodedPreorder.le_toIteration_iff`); hence the embedding reflects the
order, and a condition of the iteration is compatible with `⟨p, 1_Q⟩` exactly when its first entry
is compatible with `p`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.preorderTopFormula`: the formula saying that a relation is
  reflexive on a set and transitive, with a greatest element in the set, and its forcing
  characterization `TauCeti.Forcing.CodedPreorder.forces_preorderTopFormula_iff`.
* `TauCeti.Forcing.CodedPreorder.PreorderName`: a `P`-name for a preorder with a weakest
  condition.
* `TauCeti.Forcing.CodedPreorder.iteration`: the two-step iteration `P * Q`, a preorder coded in
  `M`, with its conditions `TauCeti.Forcing.CodedPreorder.iterationMk` and their order
  `TauCeti.Forcing.CodedPreorder.iterationMk_le_iterationMk_iff`.
* `TauCeti.Forcing.CodedPreorder.iterationFst`: the projection to the first stage.
* `TauCeti.Forcing.CodedPreorder.toIteration`: the embedding `p ↦ ⟨p, 1_Q⟩` of the first stage.
* `TauCeti.Forcing.CodedPreorder.exists_le_toIteration_and_le_iff`: compatibility with the image
  of the embedding.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VIII, §5 (two-step iterations: the conditions `⟨p, τ⟩` with `τ ∈ dom(π)` and
  `p ⊩ τ ∈ π`, their order, and the embedding `p ↦ ⟨p, 1_Q⟩`).
* Asaf Karagila, *Forcing and Symmetric Extensions*, version of 24 August 2026, §6.1,
  Definition 6.1 and the remark on set-sized names after it.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 16, two-step
  iteration.
-/

public section

universe u v w

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet BoundedFormula

variable {M : ZFSet.{u}} {P : CodedPreorder M}

/-! ### Preorders with a greatest element -/

/-- The formula saying that `R` (variable `1`) is reflexive on `C` (variable `0`) and transitive,
and that `t` (variable `2`) is a greatest element of `C`: `t ∈ C` and `⟨x, t⟩ ∈ R` for every
`x ∈ C`. Unlike `TauCeti.Forcing.CodedPreorder.preorderFormula`, it does not ask `R` to be a
relation on `C`. -/
def preorderTopFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 0, Sum.inl 1] set.pairMemFormula) ⊓
    ∀' ∀' ∀' (
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 1] set.pairMemFormula ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inl 1] set.pairMemFormula ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 2, Sum.inl 1] set.pairMemFormula) ⊓
    mem.boundedFormula₂ (var (Sum.inl 2)) (var (Sum.inl 0)) ⊓
    ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 2, Sum.inl 1] set.pairMemFormula)

/-- **Absoluteness of `preorderTopFormula`.** In a transitive set `M`, the formula holds of
`C`, `R` and `t` exactly when `R` is reflexive on `C` and transitive, `t ∈ C`, and `⟨x, t⟩ ∈ R`
for every `x ∈ C`. -/
theorem realize_preorderTopFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    preorderTopFormula.Realize v ↔
      (∀ x ∈ (v 0 : ZFSet.{u}), pair x x ∈ (v 1 : ZFSet.{u})) ∧
      (∀ x y z, pair x y ∈ (v 1 : ZFSet.{u}) → pair y z ∈ (v 1 : ZFSet.{u}) →
        pair x z ∈ (v 1 : ZFSet.{u})) ∧
      (v 2 : ZFSet.{u}) ∈ (v 0 : ZFSet.{u}) ∧
      ∀ x ∈ (v 0 : ZFSet.{u}), pair x (v 2 : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) := by
  rw [preorderTopFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, realize_rel₂,
    Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, relMap_mem_coe,
    Matrix.empty_eq (default : Fin 0 → M), Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Subtype.forall,
    hM.forall_mem_imp_iff_forall_mem (v 0).prop, and_assoc]
  -- The variables of the transitivity clause range over `M`; a pair in `v 1` has its entries in
  -- `M`, by transitivity.
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h x y z hxy hyz ↦ h x ?_ y ?_ z ?_ hxy hyz, fun h x _ y _ z _ ↦ h x y z⟩
  · exact hM.mem_of_pair_mem_left (hM.mem_trans hxy (v 1).prop)
  · exact hM.mem_of_pair_mem_right (hM.mem_trans hxy (v 1).prop)
  · exact hM.mem_of_pair_mem_right (hM.mem_trans hyz (v 1).prop)

section Forces

variable {P' : Type v} [Preorder P'] {N : Set (PName.{v, w} P')} {p : P'}

/-- Forcing of `set.pairMemFormula` depends only on the names assigned to its three variables. -/
private theorem forces_pairMemFormula_congr {f g : Fin 3 → N} {xs ys : Fin 0 → N}
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) :
    PName.Forces N set.pairMemFormula f xs p ↔ PName.Forces N set.pairMemFormula g ys p := by
  rw [show f = g from funext <| Fin.cases h₀ <| Fin.cases h₁ <| Fin.cases h₂ fun i ↦ i.elim0,
    Subsingleton.elim xs ys]

/-- **Forcing `preorderTopFormula`.** A condition `p` forces names `C`, `R` and `T` to satisfy
`TauCeti.Forcing.CodedPreorder.preorderTopFormula`, the quantifiers ranging over the family `N`,
exactly when every strengthening of `p` forcing `σ ∈ C` forces `⟨σ, σ⟩ ∈ R` and `⟨σ, T⟩ ∈ R`, a
strengthening forcing `⟨σ, τ⟩ ∈ R` and `⟨τ, ρ⟩ ∈ R` forces `⟨σ, ρ⟩ ∈ R`, and `p` forces
`T ∈ C`. Here `⟨σ, τ⟩ ∈ R` is `set.pairMemFormula` at `σ`, `τ` and `R`. -/
theorem forces_preorderTopFormula_iff {C R T : N} :
    PName.Forces N preorderTopFormula ![C, R, T] default p ↔
      (∀ σ : N, ∀ q ≤ p, σ.val.ForcesMem C.val q →
        PName.Forces N set.pairMemFormula ![σ, σ, R] default q) ∧
      (∀ σ τ ρ : N, ∀ q ≤ p, PName.Forces N set.pairMemFormula ![σ, τ, R] default q →
        ∀ r ≤ q, PName.Forces N set.pairMemFormula ![τ, ρ, R] default r →
          PName.Forces N set.pairMemFormula ![σ, ρ, R] default r) ∧
      T.val.ForcesMem C.val p ∧
      (∀ σ : N, ∀ q ≤ p, σ.val.ForcesMem C.val q →
        PName.Forces N set.pairMemFormula ![σ, T, R] default q) := by
  simp only [preorderTopFormula, PName.forces_inf, PName.forces_all, PName.forces_imp,
    PName.forces_mem_boundedFormula₂, PName.forces_relabel, Term.toVar_var, Function.comp_apply,
    Matrix.empty_eq (default : Fin 0 → N), Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val, and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr Iff.rfl ?_))
  · refine forall₃_congr fun σ q _ ↦ imp_congr_right fun _ ↦ ?_
    exact forces_pairMemFormula_congr rfl rfl rfl
  · refine forall₄_congr fun σ τ ρ q ↦ forall_congr' fun _ ↦ imp_congr ?_ <|
      forall₂_congr fun r _ ↦ imp_congr ?_ ?_ <;>
    exact forces_pairMemFormula_congr rfl rfl rfl
  · refine forall₃_congr fun σ q _ ↦ imp_congr_right fun _ ↦ ?_
    exact forces_pairMemFormula_congr rfl rfl rfl

end Forces

/-! ### Names for a preorder with a weakest condition -/

variable (P) in
/-- A **name for a preorder with a weakest condition** over a preorder `P` coded in `M`: codes in
`M` of names `Q` (`carrier`), `≤_Q` (`rel`) and `1_Q` (`one`), such that every condition of `P`
forces `≤_Q` to be reflexive on `Q` and transitive, with `1_Q ∈ Q` lying above every member of `Q`
(`TauCeti.Forcing.CodedPreorder.preorderTopFormula`), the quantifiers ranging over the ground
names. The code of `1_Q` occurs as the first entry of a pair in the code of `Q`, so that `⟨p, 1_Q⟩`
is a condition of the two-step iteration `TauCeti.Forcing.CodedPreorder.iteration`. -/
@[ext]
structure PreorderName where
  /-- The code of the name `Q` for the set of conditions. -/
  carrier : M
  /-- The code of the name `≤_Q` for the order, a set of ordered pairs. -/
  rel : M
  /-- The code of the name `1_Q` for the weakest condition. -/
  one : M
  /-- The code of `Q` is a name code. -/
  isNameCode_carrier : P.IsNameCode carrier
  /-- The code of `≤_Q` is a name code. -/
  isNameCode_rel : P.IsNameCode rel
  /-- The code of `1_Q` is a first entry of a pair in the code of `Q`. -/
  exists_pair_one_mem_carrier : ∃ q, pair (one : ZFSet.{u}) q ∈ (carrier : ZFSet.{u})
  /-- Every condition forces `≤_Q` to be reflexive on `Q` and transitive, with `1_Q ∈ Q` above every
  member of `Q`. -/
  forces_preorderTopFormula (p : P.Cond) : PName.Forces P.groundNames preorderTopFormula
    ![P.groundName carrier isNameCode_carrier, P.groundName rel isNameCode_rel,
      P.groundName one (isNameCode_carrier.of_pair_mem exists_pair_one_mem_carrier.choose_spec).1]
    default p

namespace PreorderName

variable (Q : P.PreorderName) {p q : P.Cond}

/-- The domain of the name `Q`: the first entries `σ` of the pairs `⟨σ, q⟩` in its code. The
second entries of the conditions of the two-step iteration range over this set. -/
def dom : ZFSet.{u} :=
  (⋃₀ ⋃₀ (Q.carrier : ZFSet.{u})).sep fun σ ↦ ∃ q, pair σ q ∈ (Q.carrier : ZFSet.{u})

variable {Q} in
@[simp]
theorem mem_dom {σ : ZFSet.{u}} : σ ∈ Q.dom ↔ ∃ q, pair σ q ∈ (Q.carrier : ZFSet.{u}) := by
  rw [dom, mem_sep, and_iff_right_iff_imp]
  rintro ⟨q, hq⟩
  exact mem_sUnion_of_mem (mem_pair.2 (.inl rfl)) (mem_sUnion_of_mem (pair_mem_pair σ q) hq)

variable {Q} in
/-- The members of the domain of `Q` are name codes. -/
theorem isNameCode_of_mem_dom {σ : ZFSet.{u}} (h : σ ∈ Q.dom) : P.IsNameCode σ :=
  let ⟨_, hq⟩ := mem_dom.1 h
  (Q.isNameCode_carrier.of_pair_mem hq).1

variable {Q} in
/-- Over a transitive set `M`, the members of the domain of `Q` are elements of `M`. -/
theorem mem_of_mem_dom (hM : M.IsTransitive) {σ : ZFSet.{u}} (h : σ ∈ Q.dom) : σ ∈ M :=
  let ⟨_, hq⟩ := mem_dom.1 h
  hM.mem_of_pair_mem_left (hM.mem_trans hq Q.carrier.prop)

theorem one_mem_dom : (Q.one : ZFSet.{u}) ∈ Q.dom :=
  mem_dom.2 Q.exists_pair_one_mem_carrier

/-- The ground name `≤_Q` coded by `Q.rel`. -/
noncomputable def relName : P.groundNames :=
  P.groundName Q.rel Q.isNameCode_rel

theorem relName_eq : Q.relName = P.groundName Q.rel Q.isNameCode_rel :=
  (rfl)

@[simp]
theorem coe_relName : (Q.relName : PName.{u + 1, u} P.Cond) = P.decodeName Q.rel :=
  coe_groundName _ _

/-- The ground name `1_Q` coded by `Q.one`. -/
noncomputable def oneName : P.groundNames :=
  P.groundName Q.one (isNameCode_of_mem_dom Q.one_mem_dom)

theorem oneName_eq : Q.oneName = P.groundName Q.one (isNameCode_of_mem_dom Q.one_mem_dom) :=
  (rfl)

@[simp]
theorem coe_oneName : (Q.oneName : PName.{u + 1, u} P.Cond) = P.decodeName Q.one :=
  coe_groundName _ _

/-- The defining property of a name for a preorder with a weakest condition, read through
`TauCeti.Forcing.CodedPreorder.forces_preorderTopFormula_iff`. -/
private theorem forces_preorderTopFormula_iff' :
    (∀ σ : P.groundNames, ∀ r ≤ p, σ.val.ForcesMem (P.decodeName Q.carrier) r →
        PName.Forces P.groundNames set.pairMemFormula ![σ, σ, Q.relName] default r) ∧
      (∀ σ τ ρ : P.groundNames, ∀ q ≤ p,
        PName.Forces P.groundNames set.pairMemFormula ![σ, τ, Q.relName] default q →
        ∀ r ≤ q, PName.Forces P.groundNames set.pairMemFormula ![τ, ρ, Q.relName] default r →
          PName.Forces P.groundNames set.pairMemFormula ![σ, ρ, Q.relName] default r) ∧
      (P.decodeName Q.one).ForcesMem (P.decodeName Q.carrier) p ∧
      (∀ σ : P.groundNames, ∀ r ≤ p, σ.val.ForcesMem (P.decodeName Q.carrier) r →
        PName.Forces P.groundNames set.pairMemFormula ![σ, Q.oneName, Q.relName] default r) :=
  by
  rw [relName_eq, oneName_eq]
  simpa only [coe_groundName] using forces_preorderTopFormula_iff.1 (Q.forces_preorderTopFormula p)

/-- Every condition forces `1_Q ∈ Q`. -/
theorem forcesMem_one (p : P.Cond) : (P.decodeName Q.one).ForcesMem (P.decodeName Q.carrier) p :=
  (Q.forces_preorderTopFormula_iff' (p := p)).2.2.1

/-- A condition forcing `σ ∈ Q` forces `⟨σ, σ⟩ ∈ ≤_Q`. -/
theorem forces_pairMemFormula_self {σ : P.groundNames}
    (h : σ.val.ForcesMem (P.decodeName Q.carrier) p) :
    PName.Forces P.groundNames set.pairMemFormula ![σ, σ, Q.relName] default p :=
  Q.forces_preorderTopFormula_iff'.1 σ p le_rfl h

/-- A condition forcing `σ ∈ Q` forces `⟨σ, 1_Q⟩ ∈ ≤_Q`. -/
theorem forces_pairMemFormula_one {σ : P.groundNames}
    (h : σ.val.ForcesMem (P.decodeName Q.carrier) p) :
    PName.Forces P.groundNames set.pairMemFormula ![σ, Q.oneName, Q.relName] default p :=
  Q.forces_preorderTopFormula_iff'.2.2.2 σ p le_rfl h

/-- A condition forcing `⟨σ, τ⟩ ∈ ≤_Q` and `⟨τ, ρ⟩ ∈ ≤_Q` forces `⟨σ, ρ⟩ ∈ ≤_Q`. -/
theorem forces_pairMemFormula_trans {σ τ ρ : P.groundNames}
    (h₁ : PName.Forces P.groundNames set.pairMemFormula ![σ, τ, Q.relName] default p)
    (h₂ : PName.Forces P.groundNames set.pairMemFormula ![τ, ρ, Q.relName] default p) :
    PName.Forces P.groundNames set.pairMemFormula ![σ, ρ, Q.relName] default p :=
  Q.forces_preorderTopFormula_iff'.2.1 σ τ ρ p le_rfl h₁ p le_rfl h₂

section Ground

variable (hM : M.IsTransitive)
include hM

/-- Over a transitive set, being the first entry of a pair in the code of `Q`, for an
entry of a tuple, is definable. -/
private theorem definable_exists_pair_mem_carrier {α : Type*} (i : α) :
    (Set.univ : Set M).Definable Language.set
      {w : α → M | ∃ q, pair (w i : ZFSet.{u}) q ∈ (Q.carrier : ZFSet.{u})} := by
  have h := Set.Definable.ofPred_const (L := Language.set) (p := fun (w : α → M) (X : M) ↦
      ∃ q : M, pair (w i : ZFSet.{u}) q ∈ (X : ZFSet.{u}))
    (Set.Definable.ofPred_exists (L := Language.set) (hM.definable_pair_mem _ _ _ _))
    (Set.mem_univ Q.carrier)
  convert h using 1
  ext w
  -- The second entry of a pair in the code of `Q` belongs to `M`, by transitivity.
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨⟨q, hM.mem_of_pair_mem_right (hM.mem_trans hq Q.carrier.prop)⟩, hq⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, hq⟩⟩

/-- Over a transitive set, membership in the domain of `Q`, for an entry of a tuple, is
definable. -/
theorem definable_mem_dom {α : Type*} (i : α) :
    (Set.univ : Set M).Definable Language.set {w : α → M | (w i : ZFSet.{u}) ∈ Q.dom} := by
  simpa only [mem_dom] using Q.definable_exists_pair_mem_carrier hM i

/-- Over a transitive model of ZF, the domain of `Q` is an element of the model. -/
theorem dom_mem [M ⊨ Theory.zf] : Q.dom ∈ M :=
  hM.sep_mem_of_definable (Q.definable_exists_pair_mem_carrier hM 0)
    (hM.sUnion_mem (hM.sUnion_mem Q.carrier.prop))

end Ground

end PreorderName

/-! ### The two-step iteration -/

section Iteration

variable (Q : P.PreorderName)

/-- The elements of the set of conditions of the two-step iteration: the pairs `⟨p, σ⟩` with `σ`
in the domain of `Q` and `p ⊩ σ ∈ Q`. -/
private def IsIterationPair (z : ZFSet.{u}) : Prop :=
  ∃ (p : P.Cond) (σ : M) (_ : (σ : ZFSet.{u}) ∈ Q.dom), z = pair p.val σ ∧
    (P.decodeName σ).ForcesMem (P.decodeName Q.carrier) p

/-- The elements of the order of the two-step iteration: the pairs of `⟨p', σ'⟩` and `⟨p, σ⟩`, with
`σ` and `σ'` in the domain of `Q`, such that `p' ≤ p` and `p' ⊩ ⟨σ', σ⟩ ∈ ≤_Q`. -/
private def IsIterationLE (z : ZFSet.{u}) : Prop :=
  ∃ (p p' : P.Cond) (σ σ' : M) (hσ : (σ : ZFSet.{u}) ∈ Q.dom) (hσ' : (σ' : ZFSet.{u}) ∈ Q.dom),
    z = pair (pair p'.val σ') (pair p.val σ) ∧ p' ≤ p ∧
      PName.Forces P.groundNames set.pairMemFormula
        ![P.groundName σ' (PreorderName.isNameCode_of_mem_dom hσ'),
          P.groundName σ (PreorderName.isNameCode_of_mem_dom hσ), Q.relName] default p'

variable (P) in
/-- The code of the set of conditions of the two-step iteration. -/
private noncomputable def iterationCarrier : ZFSet.{u} :=
  (prod (P.carrier : ZFSet.{u}) Q.dom).sep (IsIterationPair Q)

variable (P) in
/-- The code of the order of the two-step iteration. -/
private noncomputable def iterationRel : ZFSet.{u} :=
  (prod (iterationCarrier P Q) (iterationCarrier P Q)).sep (IsIterationLE Q)

private theorem mem_iterationCarrier {z : ZFSet.{u}} :
    z ∈ iterationCarrier P Q ↔ IsIterationPair Q z := by
  rw [iterationCarrier, mem_sep, and_iff_right_iff_imp]
  rintro ⟨p, σ, hσ, rfl, -⟩
  exact pair_mem_prod.2 ⟨p.mem_carrier, hσ⟩

/-- The pair of `⟨p', σ'⟩` and `⟨p, σ⟩`, two elements of the set of conditions of the two-step
iteration, belongs to its order exactly when `p' ≤ p` and `p' ⊩ ⟨σ', σ⟩ ∈ ≤_Q`. -/
private theorem pair_pair_mem_iterationRel_iff {p p' : P.Cond} {σ σ' : M}
    (hσ : (σ : ZFSet.{u}) ∈ Q.dom) (hσ' : (σ' : ZFSet.{u}) ∈ Q.dom)
    (h : (P.decodeName σ).ForcesMem (P.decodeName Q.carrier) p)
    (h' : (P.decodeName σ').ForcesMem (P.decodeName Q.carrier) p') :
    pair (pair p'.val σ') (pair p.val σ) ∈ iterationRel P Q ↔ p' ≤ p ∧
      PName.Forces P.groundNames set.pairMemFormula
        ![P.groundName σ' (PreorderName.isNameCode_of_mem_dom hσ'),
          P.groundName σ (PreorderName.isNameCode_of_mem_dom hσ), Q.relName] default p' := by
  rw [iterationRel, mem_sep, pair_mem_prod, mem_iterationCarrier, mem_iterationCarrier]
  refine ⟨fun ⟨_, ⟨p₁, p₁', σ₁, σ₁', hσ₁, hσ₁', hz, hle, hF⟩⟩ ↦ ?_,
    fun hle ↦ ⟨⟨⟨p', σ', hσ', rfl, h'⟩, ⟨p, σ, hσ, rfl, h⟩⟩, p, p', σ, σ', hσ, hσ', rfl, hle⟩⟩
  -- The entries of the pairs determine the conditions and the codes.
  obtain ⟨h₁, h₂⟩ := pair_inj.1 hz
  obtain ⟨hp', hσ'₁⟩ := pair_inj.1 h₁
  obtain ⟨hp, hσ₁⟩ := pair_inj.1 h₂
  obtain rfl := Cond.ext hp
  obtain rfl := Cond.ext hp'
  obtain rfl := Subtype.ext hσ₁
  obtain rfl := Subtype.ext hσ'₁
  exact ⟨hle, hF⟩

/-- The order of the two-step iteration is reflexive. -/
private theorem pair_mem_iterationRel_refl {z : ZFSet.{u}} (hz : z ∈ iterationCarrier P Q) :
    pair z z ∈ iterationRel P Q := by
  obtain ⟨p, σ, hσ, rfl, h⟩ := (mem_iterationCarrier Q).1 hz
  refine (pair_pair_mem_iterationRel_iff Q hσ hσ h h).2 ⟨le_rfl, Q.forces_pairMemFormula_self ?_⟩
  rwa [coe_groundName]

/-- The order of the two-step iteration is transitive. -/
private theorem pair_mem_iterationRel_trans {a b c : ZFSet.{u}} (hab : pair a b ∈ iterationRel P Q)
    (hbc : pair b c ∈ iterationRel P Q) : pair a c ∈ iterationRel P Q := by
  have hmem {x y : ZFSet.{u}} (h : pair x y ∈ iterationRel P Q) :
      x ∈ iterationCarrier P Q ∧ y ∈ iterationCarrier P Q :=
    pair_mem_prod.1 (mem_sep.1 h).1
  obtain ⟨p₁, σ₁, hσ₁, rfl, h₁⟩ := (mem_iterationCarrier Q).1 (hmem hab).1
  obtain ⟨p₂, σ₂, hσ₂, rfl, h₂⟩ := (mem_iterationCarrier Q).1 (hmem hab).2
  obtain ⟨p₃, σ₃, hσ₃, rfl, h₃⟩ := (mem_iterationCarrier Q).1 (hmem hbc).2
  obtain ⟨h₁₂, hF₁₂⟩ := (pair_pair_mem_iterationRel_iff Q hσ₂ hσ₁ h₂ h₁).1 hab
  obtain ⟨h₂₃, hF₂₃⟩ := (pair_pair_mem_iterationRel_iff Q hσ₃ hσ₂ h₃ h₂).1 hbc
  exact (pair_pair_mem_iterationRel_iff Q hσ₃ hσ₁ h₃ h₁).2
    ⟨h₁₂.trans h₂₃, Q.forces_pairMemFormula_trans hF₁₂ (hF₂₃.mono h₁₂)⟩

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- Over a transitive model of ZF, forcing `⟨σ, τ⟩ ∈ R` at a condition, where the condition and
codes of `σ`, `τ` and `R` are entries of a tuple, is definable. -/
private theorem definable_forces_pairMemFormula {α : Type*} (i j k l : α) :
    (Set.univ : Set M).Definable Language.set {w : α → M |
      ∃ (hc : (w i : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (hj : P.IsNameCode (w j))
        (hk : P.IsNameCode (w k)) (hl : P.IsNameCode (w l)),
        PName.Forces P.groundNames set.pairMemFormula
          ![P.groundName (w j) hj, P.groundName (w k) hk, P.groundName (w l) hl] default
          ⟨w i, hc⟩} := by
  convert (definable_forces (P := P) hM set.pairMemFormula).preimage_comp
    (fun o : Option (Fin 3 ⊕ Fin 0) ↦ o.elim i (Sum.elim ![j, k, l] Fin.elim0)) using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Option.elim]
  constructor
  · rintro ⟨hc, hj, hk, hl, hF⟩
    refine ⟨hc, Sum.elim ![P.groundName (w j) hj, P.groundName (w k) hk,
      P.groundName (w l) hl] Fin.elim0, ?_, ?_⟩
    · rintro (i | i)
      · refine Fin.cases ⟨hj, ?_⟩ (Fin.cases ⟨hk, ?_⟩ (Fin.cases ⟨hl, ?_⟩ fun i ↦ i.elim0)) i <;>
          simp
      · exact i.elim0
    · rwa [Sum.elim_comp_inl, Subsingleton.elim (Sum.elim _ Fin.elim0 ∘ Sum.inr) default]
  · rintro ⟨hc, τ, hτ, hF⟩
    have h₀ := hτ (.inl 0)
    have h₁ := hτ (.inl 1)
    have h₂ := hτ (.inl 2)
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h₀ h₁ h₂
    refine ⟨hc, h₀.1, h₁.1, h₂.1, ?_⟩
    -- The names `τ` are those coded by the entries `j`, `k` and `l` of the tuple.
    rwa [Subsingleton.elim (τ ∘ Sum.inr) default, show τ ∘ Sum.inl =
        ![P.groundName (w j) h₀.1, P.groundName (w k) h₁.1, P.groundName (w l) h₂.1] from
      funext <| Fin.cases (Subtype.ext (h₀.2.symm.trans (coe_groundName _ _).symm)) <|
        Fin.cases (Subtype.ext (h₁.2.symm.trans (coe_groundName _ _).symm)) <|
        Fin.cases (Subtype.ext (h₂.2.symm.trans (coe_groundName _ _).symm)) fun i ↦ i.elim0] at hF

private theorem definable_isIterationPair :
    (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | IsIterationPair Q (v 0)} := by
  -- The entries of `w` are `z`, `p`, `σ` and, last, the code `X` of `Q`, which is then fixed.
  have h := Set.Definable.ofPred_const (L := Language.set)
    (p := fun (w : Fin 1 ⊕ Fin 2 → M) (X : M) ↦
      (w (.inl 0) : ZFSet.{u}) = pair (w (.inr 0)) (w (.inr 1)) ∧
        (w (.inr 1) : ZFSet.{u}) ∈ Q.dom ∧
        ∃ hc : (w (.inr 0) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName (w (.inr 1))).ForcesMem (P.decodeName X) ⟨w (.inr 0), hc⟩)
    ((hM.definable_eq_pair _ _ _ _).inter <| (Q.definable_mem_dom hM _).inter <| by
      simpa using (definable_forcesMem (P := P) hM).preimage_comp
        (![.inl (.inr 0), .inl (.inr 1), .inr ()] : Fin 3 → (Fin 1 ⊕ Fin 2) ⊕ Unit))
    (Set.mem_univ Q.carrier)
  convert h.exists_of_finite using 1
  ext v
  simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨p, σ, hσ, hz, hF⟩
    exact ⟨![⟨p.val, p.val_mem hM⟩, σ], hz, hσ, p.mem_carrier, hF⟩
  · rintro ⟨u, hz, hσ, hc, hF⟩
    exact ⟨⟨u 0, hc⟩, u 1, hσ, hz, hF⟩

private theorem definable_isIterationLE :
    (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | IsIterationLE Q (v 0)} := by
  -- The entries of `w` are `z`, then `p`, `p'`, `σ`, `σ'`, `⟨p', σ'⟩` and `⟨p, σ⟩`, and, last,
  -- the code `R` of `≤_Q`, which is then fixed.
  have h := Set.Definable.ofPred_const (L := Language.set)
    (p := fun (w : Fin 1 ⊕ Fin 6 → M) (R : M) ↦
      (w (.inr 4) : ZFSet.{u}) = pair (w (.inr 1)) (w (.inr 3)) ∧
      (w (.inr 5) : ZFSet.{u}) = pair (w (.inr 0)) (w (.inr 2)) ∧
      (w (.inl 0) : ZFSet.{u}) = pair (w (.inr 4)) (w (.inr 5)) ∧
      pair (w (.inr 1) : ZFSet.{u}) (w (.inr 0)) ∈ (P.rel : ZFSet.{u}) ∧
      (w (.inr 2) : ZFSet.{u}) ∈ Q.dom ∧ (w (.inr 3) : ZFSet.{u}) ∈ Q.dom ∧
      ∃ (hc : (w (.inr 1) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}))
        (hj : P.IsNameCode (w (.inr 3))) (hk : P.IsNameCode (w (.inr 2))) (hl : P.IsNameCode R),
        PName.Forces P.groundNames set.pairMemFormula
          ![P.groundName (w (.inr 3)) hj, P.groundName (w (.inr 2)) hk, P.groundName R hl]
          default ⟨w (.inr 1), hc⟩)
    ((hM.definable_eq_pair _ _ _ _).inter <| (hM.definable_eq_pair _ _ _ _).inter <|
      (hM.definable_eq_pair _ _ _ _).inter <| (P.definable_pair_mem_rel hM _ _).inter <|
      (Q.definable_mem_dom hM _).inter <| (Q.definable_mem_dom hM _).inter <|
      definable_forces_pairMemFormula hM _ _ _ _)
    (Set.mem_univ Q.rel)
  convert h.exists_of_finite using 1
  ext v
  simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨p, p', σ, σ', hσ, hσ', hz, hle, hF⟩
    -- `⟨p', σ'⟩` and `⟨p, σ⟩` belong to `M`, being entries of the pair `v 0 ∈ M`.
    have hzM : pair (pair p'.val σ') (pair p.val σ) ∈ M := hz ▸ (v 0).prop
    rw [PreorderName.relName_eq] at hF
    exact ⟨![⟨p.val, p.val_mem hM⟩, ⟨p'.val, p'.val_mem hM⟩, σ, σ',
      ⟨_, hM.mem_of_pair_mem_left hzM⟩, ⟨_, hM.mem_of_pair_mem_right hzM⟩], rfl, rfl, hz,
      Cond.le_def.1 hle, hσ, hσ', p'.mem_carrier, PreorderName.isNameCode_of_mem_dom hσ',
      PreorderName.isNameCode_of_mem_dom hσ, Q.isNameCode_rel, hF⟩
  · rintro ⟨u, ha, hb, hz, hle, hσ, hσ', hc, _, _, _, hF⟩
    refine ⟨⟨u 0, (P.mem_carrier_of_pair_mem_rel hle).2⟩, ⟨u 1, hc⟩, u 2, u 3, hσ, hσ', ?_,
      Cond.le_def.2 hle, ?_⟩
    · rw [hz, ha, hb]
    · rwa [PreorderName.relName_eq]

private theorem iterationCarrier_mem : iterationCarrier P Q ∈ M :=
  hM.sep_mem_of_definable (definable_isIterationPair Q hM)
    (hM.prod_mem P.carrier.prop (Q.dom_mem hM))

private theorem iterationRel_mem : iterationRel P Q ∈ M :=
  hM.sep_mem_of_definable (definable_isIterationLE Q hM)
    (hM.prod_mem (iterationCarrier_mem Q hM) (iterationCarrier_mem Q hM))

variable (P) in
/-- **The two-step iteration** `P * Q` of a preorder `P` coded in a transitive model `M` of ZF and
a `P`-name `Q` for a preorder with a weakest condition: the preorder coded in `M` whose
conditions are the pairs `⟨p, σ⟩` of a condition `p` of `P` and a member `σ` of the domain of
`Q` with `p ⊩ σ ∈ Q` (`TauCeti.Forcing.CodedPreorder.mem_carrier_iteration`), ordered by
`⟨p', σ'⟩ ≤ ⟨p, σ⟩ ↔ p' ≤ p ∧ p' ⊩ ⟨σ', σ⟩ ∈ ≤_Q`
(`TauCeti.Forcing.CodedPreorder.iterationMk_le_iterationMk_iff`). -/
noncomputable def iteration : CodedPreorder M where
  carrier := ⟨iterationCarrier P Q, iterationCarrier_mem Q hM⟩
  rel := ⟨iterationRel P Q, iterationRel_mem Q hM⟩
  rel_subset := sep_subset
  pair_mem_rel_refl _ := pair_mem_iterationRel_refl Q
  pair_mem_rel_trans _ _ _ := pair_mem_iterationRel_trans Q

/-- **The conditions of the two-step iteration.** They are the pairs `⟨p, σ⟩` of a condition `p`
of `P` and a member `σ` of the domain of `Q` such that `p` forces the name coded by `σ` to belong
to `Q`. -/
theorem mem_carrier_iteration {z : ZFSet.{u}} :
    z ∈ ((P.iteration Q hM).carrier : ZFSet.{u}) ↔
      ∃ (p : P.Cond) (σ : M) (_ : (σ : ZFSet.{u}) ∈ Q.dom), z = pair p.val σ ∧
        (P.decodeName σ).ForcesMem (P.decodeName Q.carrier) p :=
  mem_iterationCarrier Q

variable {Q} {p p' : P.Cond} {σ σ' : M} {hσ : (σ : ZFSet.{u}) ∈ Q.dom}
  {hσ' : (σ' : ZFSet.{u}) ∈ Q.dom} {h : (P.decodeName σ).ForcesMem (P.decodeName Q.carrier) p}
  {h' : (P.decodeName σ').ForcesMem (P.decodeName Q.carrier) p'}

variable (p σ hσ h) in
/-- The condition `⟨p, σ⟩` of the two-step iteration, for a condition `p` of `P` and a member `σ`
of the domain of `Q` such that `p ⊩ σ ∈ Q`. -/
noncomputable def iterationMk : (P.iteration Q hM).Cond :=
  ⟨pair p.val σ, (mem_carrier_iteration Q hM).2 ⟨p, σ, hσ, rfl, h⟩⟩

@[simp]
theorem val_iterationMk : (iterationMk hM p σ hσ h).val = pair p.val σ :=
  (rfl)

/-- Every condition of the two-step iteration is of the form `⟨p, σ⟩`. -/
theorem exists_eq_iterationMk (c : (P.iteration Q hM).Cond) :
    ∃ (p : P.Cond) (σ : M) (hσ : (σ : ZFSet.{u}) ∈ Q.dom)
      (h : (P.decodeName σ).ForcesMem (P.decodeName Q.carrier) p), c = iterationMk hM p σ hσ h := by
  obtain ⟨p, σ, hσ, hc, h⟩ := (mem_carrier_iteration Q hM).1 c.mem_carrier
  exact ⟨p, σ, hσ, h, Cond.ext hc⟩

/-- Conditions `⟨p, σ⟩` of the two-step iteration are equal exactly when their entries are. -/
@[simp]
theorem iterationMk_inj :
    iterationMk hM p σ hσ h = iterationMk hM p' σ' hσ' h' ↔ p = p' ∧ σ = σ' := by
  rw [Cond.ext_iff, val_iterationMk, val_iterationMk, pair_inj, Cond.ext_iff, Subtype.ext_iff]

/-- **The order of the two-step iteration.** `⟨p, σ⟩ ≤ ⟨p', σ'⟩` exactly when `p ≤ p'` and `p`
forces `⟨σ, σ'⟩ ∈ ≤_Q`. -/
theorem iterationMk_le_iterationMk_iff :
    iterationMk hM p σ hσ h ≤ iterationMk hM p' σ' hσ' h' ↔ p ≤ p' ∧
      PName.Forces P.groundNames set.pairMemFormula
        ![P.groundName σ (PreorderName.isNameCode_of_mem_dom hσ),
          P.groundName σ' (PreorderName.isNameCode_of_mem_dom hσ'), Q.relName] default p :=
  pair_pair_mem_iterationRel_iff Q hσ' hσ h' h

/-- The first entry of a condition of the two-step iteration. -/
private noncomputable def iterationFstFun (c : (P.iteration Q hM).Cond) : P.Cond :=
  ((mem_carrier_iteration Q hM).1 c.mem_carrier).choose

private theorem iterationFstFun_iterationMk :
    iterationFstFun hM (iterationMk hM p σ hσ h) = p := by
  obtain ⟨σ₀, -, hσ₀, -⟩ :=
    ((mem_carrier_iteration Q hM).1 (iterationMk hM p σ hσ h).mem_carrier).choose_spec
  exact Cond.ext (pair_inj.1 hσ₀).1.symm

variable (Q) in
/-- **The projection of the two-step iteration to its first stage**, `⟨p, σ⟩ ↦ p`. -/
noncomputable def iterationFst : (P.iteration Q hM).Cond →o P.Cond where
  toFun := iterationFstFun hM
  monotone' c d hcd := by
    obtain ⟨p, σ, hσ, h, rfl⟩ := exists_eq_iterationMk hM c
    obtain ⟨p', σ', hσ', h', rfl⟩ := exists_eq_iterationMk hM d
    rw [iterationFstFun_iterationMk, iterationFstFun_iterationMk]
    exact ((iterationMk_le_iterationMk_iff hM).1 hcd).1

@[simp]
theorem iterationFst_iterationMk : iterationFst Q hM (iterationMk hM p σ hσ h) = p :=
  iterationFstFun_iterationMk hM

/-- **The projection to the first stage lifts strengthenings.** Below a condition `c` of the
two-step iteration, every strengthening of its first entry is the first entry of a condition. -/
theorem exists_le_iterationFst_eq {c : (P.iteration Q hM).Cond} (hp : p ≤ iterationFst Q hM c) :
    ∃ d ≤ c, iterationFst Q hM d = p := by
  obtain ⟨p', σ, hσ, h, rfl⟩ := exists_eq_iterationMk hM c
  rw [iterationFst_iterationMk] at hp
  refine ⟨iterationMk hM p σ hσ (h.mono hp),
    (iterationMk_le_iterationMk_iff hM).2 ⟨hp, Q.forces_pairMemFormula_self ?_⟩,
    iterationFst_iterationMk hM⟩
  rw [coe_groundName]
  exact h.mono hp

variable (Q) in
/-- **The canonical embedding of the first stage** into the two-step iteration, `p ↦ ⟨p, 1_Q⟩`. -/
noncomputable def toIteration : P.Cond →o (P.iteration Q hM).Cond where
  toFun p := iterationMk hM p Q.one Q.one_mem_dom (Q.forcesMem_one p)
  monotone' p p' hpp' := (iterationMk_le_iterationMk_iff hM).2 ⟨hpp',
    Q.forces_pairMemFormula_self (by rw [coe_groundName]; exact Q.forcesMem_one p)⟩

theorem toIteration_apply (p : P.Cond) :
    toIteration Q hM p = iterationMk hM p Q.one Q.one_mem_dom (Q.forcesMem_one p) :=
  (rfl)

@[simp]
theorem iterationFst_toIteration (p : P.Cond) : iterationFst Q hM (toIteration Q hM p) = p := by
  rw [toIteration_apply, iterationFst_iterationMk]

/-- **The conditions below `⟨p, 1_Q⟩`** are the conditions of the two-step iteration whose first
entry lies below `p`. -/
theorem le_toIteration_iff {c : (P.iteration Q hM).Cond} :
    c ≤ toIteration Q hM p ↔ iterationFst Q hM c ≤ p := by
  obtain ⟨p', σ, hσ, h, rfl⟩ := exists_eq_iterationMk hM c
  rw [toIteration_apply, iterationMk_le_iterationMk_iff, iterationFst_iterationMk,
    and_iff_left_iff_imp]
  -- Every condition forcing `σ ∈ Q` forces `⟨σ, 1_Q⟩ ∈ ≤_Q`.
  intro _
  rw [← PreorderName.oneName_eq]
  exact Q.forces_pairMemFormula_one (by rwa [coe_groundName])

/-- The embedding of the first stage reflects the order. -/
@[simp]
theorem toIteration_le_toIteration_iff : toIteration Q hM p ≤ toIteration Q hM p' ↔ p ≤ p' := by
  rw [le_toIteration_iff, iterationFst_toIteration]

/-- **Compatibility with the first stage.** A condition `c` of the two-step iteration is
compatible with `⟨p, 1_Q⟩` exactly when its first entry is compatible with `p`. -/
theorem exists_le_toIteration_and_le_iff {c : (P.iteration Q hM).Cond} :
    (∃ d, d ≤ toIteration Q hM p ∧ d ≤ c) ↔ ∃ r, r ≤ p ∧ r ≤ iterationFst Q hM c := by
  constructor
  · rintro ⟨d, hdp, hdc⟩
    exact ⟨iterationFst Q hM d, (le_toIteration_iff hM).1 hdp, (iterationFst Q hM).monotone hdc⟩
  · rintro ⟨r, hrp, hrc⟩
    obtain ⟨d, hdc, rfl⟩ := exists_le_iterationFst_eq hM hrc
    exact ⟨d, (le_toIteration_iff hM).2 hrp, hdc⟩

end Iteration

end TauCeti.Forcing.CodedPreorder
