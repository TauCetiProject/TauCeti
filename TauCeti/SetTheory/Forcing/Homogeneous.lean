/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.PName.Completion
public import TauCeti.SetTheory.Forcing.PName.Map
public import TauCeti.SetTheory.Forcing.RegularCompletion.Equivalence

/-!
# Automorphisms of forcing notions and weak homogeneity

An order automorphism `π` of a preorder `P` of forcing conditions acts on poset names by mapping
their conditions (`TauCeti.Forcing.PName.map`). Given a completion map `e : P → B` into a complete
Boolean algebra, `π` extends to the automorphism `ψ` of `B` with `ψ (e p) = e (π p)`
(`TauCeti.Forcing.CompletionMap.orderIsoOfOrderIso`), which acts on Boolean-weighted names by
mapping their weights (`TauCeti.Forcing.BName.map`). The two actions agree under translation of
poset names into Boolean names: translating `τ.map π` gives the image under `ψ` of the
translation of `τ`. Since `ψ` preserves all Boolean operations, the Boolean value of every formula
of set theory is equivariant (`TauCeti.Forcing.BName.truth_map`), and canonical names of ground
sets are fixed.

A preorder is *weakly homogeneous* when for any two conditions `p` and `q` some automorphism moves
`p` to a condition compatible with `q`. In the completion of a weakly homogeneous preorder, the
only elements fixed by the extensions of all automorphisms are `⊥` and `⊤`. Consequently a formula
of set theory, evaluated over a domain of names closed under these automorphisms with its
variables assigned fixed names, has Boolean value `⊥` or `⊤`: it is decided outright, by every
condition, without reference to a weakest condition. In particular this holds over the full
Boolean-valued universe for formulas whose parameters are canonical names of pre-sets.

The same holds for the forcing relation over poset names. Forcing a formula at `p` compares the
image of `p` in the regular completion with a Boolean value
(`TauCeti.Forcing.CompletionMap.forces_iff_le_truth`): if the quantifiers range over a family `N`
of poset names closed under the automorphisms and the variables are assigned fixed names, that
value is `⊥` or `⊤`. Hence either every condition forces the formula or every condition forces its
negation; in particular, a weakest condition, when there is one, decides it.

## Main declarations

* `TauCeti.Forcing.PName.map_relabel_orderIsoOfOrderIso`: translating a mapped poset name gives
  the image of the translation under the induced automorphism.
* `TauCeti.Forcing.IsWeaklyHomogeneous`: weak homogeneity of a preorder.
* `TauCeti.Forcing.IsWeaklyHomogeneous.eq_bot_or_eq_top`: in the completion of a weakly homogeneous
  preorder, an element fixed by all induced automorphisms is `⊥` or `⊤`.
* `TauCeti.Forcing.IsWeaklyHomogeneous.truth_eq_bot_or_eq_top`: the Boolean value of a formula with
  invariant domain and fixed parameters is `⊥` or `⊤`.
* `TauCeti.Forcing.IsWeaklyHomogeneous.truth_image_relabel_eq_bot_or_eq_top`: the same over the
  translations of a family of poset names closed under automorphisms.
* `TauCeti.Forcing.IsWeaklyHomogeneous.truth_univ_toBName_eq_bot_or_eq_top`: over the full
  Boolean-valued universe, formulas whose parameters are canonical names have Boolean value `⊥` or
  `⊤`.
* `TauCeti.Forcing.IsWeaklyHomogeneous.forall_forces_or_forall_forces_not`,
  `TauCeti.Forcing.IsWeaklyHomogeneous.forces_of_forces`: a formula over a family
  of poset names closed under automorphisms, with fixed parameters, is forced at every condition or
  its negation is.
* `TauCeti.Forcing.IsWeaklyHomogeneous.forall_forces_univ_toPName_or_forall_forces_not`: over all
  poset names, formulas whose parameters are canonical names are decided by every condition.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (automorphisms of
  complete Boolean algebras acting on `V^B`, and weakly homogeneous complete Boolean algebras).
* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1.
-/

public section

universe u v w

namespace TauCeti.Forcing

open FirstOrder Language

variable {P : Type u} [Preorder P] {B : Type v} [CompleteBooleanAlgebra B]

/-- Translating a poset name mapped along an order isomorphism `π`, by the completion map `f`,
gives the image under the induced isomorphism of completions of the translation of the original
name by `e`. -/
theorem PName.map_relabel_orderIsoOfOrderIso {Q : Type*} [Preorder Q] {C : Type*}
    [CompleteBooleanAlgebra C] (e : CompletionMap P B) (f : CompletionMap Q C) (π : P ≃o Q)
    (τ : PName.{u, w} P) : (τ.relabel e).map (e.orderIsoOfOrderIso f π) = (τ.map π).relabel f := by
  rw [map_relabel, relabel_map]
  exact congrArg (relabel · τ) (funext (e.orderIsoOfOrderIso_apply f π))

/-- A preorder of forcing conditions is weakly homogeneous when for any two conditions `p` and `q`
some order automorphism `π` sends `p` to a condition compatible with `q`. -/
def IsWeaklyHomogeneous (P : Type u) [Preorder P] : Prop :=
  ∀ p q : P, ∃ π : P ≃o P, ∃ r, r ≤ π p ∧ r ≤ q

theorem isWeaklyHomogeneous_iff :
    IsWeaklyHomogeneous P ↔ ∀ p q : P, ∃ π : P ≃o P, ∃ r, r ≤ π p ∧ r ≤ q :=
  Iff.rfl

namespace IsWeaklyHomogeneous

variable (hP : IsWeaklyHomogeneous P) (e : CompletionMap P B)
include hP e

/-- In the completion of a weakly homogeneous preorder, an element fixed by the automorphisms
induced by all automorphisms of the preorder is `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top {b : B} (hb : ∀ π : P ≃o P, e.orderIsoOfOrderIso e π b = b) :
    b = ⊥ ∨ b = ⊤ := by
  by_contra! h
  obtain ⟨p, hp⟩ := e.exists_le h.1
  obtain ⟨q, hq⟩ := e.exists_le (b := bᶜ) fun h' ↦ h.2 (compl_eq_bot.1 h')
  obtain ⟨π, r, hrp, hrq⟩ := hP p q
  -- `e r` lies below `e (π p) = ψ (e p) ≤ ψ b = b`, and below `e q ≤ bᶜ`.
  have hr : e r ≤ b := by
    calc e r ≤ e (π p) := OrderHomClass.mono e hrp
      _ = e.orderIsoOfOrderIso e π (e p) := (e.orderIsoOfOrderIso_apply e π p).symm
      _ ≤ e.orderIsoOfOrderIso e π b := (e.orderIsoOfOrderIso e π).monotone hp
      _ = b := hb π
  exact e.not_le_compl_of_le hr ((OrderHomClass.mono e hrq).trans hq)

variable {α : Type*} {n : ℕ}

/-- In the completion of a weakly homogeneous preorder, the Boolean value of a formula of set
theory is `⊥` or `⊤` when its quantifiers range over a domain `D` closed under the automorphisms
induced by those of the preorder, and the names assigned to its variables are fixed by them. -/
theorem truth_eq_bot_or_eq_top {D : Set (BName.{v, w} B)}
    (hD : ∀ π : P ≃o P, Set.MapsTo (BName.map (e.orderIsoOfOrderIso e π)) D D)
    (φ : Language.set.BoundedFormula α n) {v : α → D} {xs : Fin n → D}
    (hv : ∀ π a, (v a).val.map (e.orderIsoOfOrderIso e π) = v a)
    (hxs : ∀ π i, (xs i).val.map (e.orderIsoOfOrderIso e π) = xs i) :
    BName.truth D φ v xs = ⊥ ∨ BName.truth D φ v xs = ⊤ := by
  refine hP.eq_bot_or_eq_top e fun π ↦ ?_
  -- The induced automorphism maps `D` onto `D`: its inverse is induced by `π.symm`.
  have hg : Function.Surjective ((hD π).restrict _ D D) := by
    refine (hD π).restrict_surjective_iff.2 fun y hy ↦ ⟨_, hD π.symm hy, ?_⟩
    rw [BName.map_map, ← CompletionMap.orderIsoOfOrderIso_symm]
    exact (congrArg (BName.map · y) (funext (OrderIso.apply_symm_apply _))).trans (BName.map_id y)
  have hgv : (hD π).restrict _ D D ∘ v = v :=
    funext fun a ↦ Subtype.ext (((hD π).val_restrict_apply _).trans (hv π a))
  have hgxs : (hD π).restrict _ D D ∘ xs = xs :=
    funext fun i ↦ Subtype.ext (((hD π).val_restrict_apply _).trans (hxs π i))
  rw [← BName.truth_map _ hg (hD π).val_restrict_apply, hgv, hgxs]

/-- In the completion of a weakly homogeneous preorder, the Boolean value of a formula of set
theory is `⊥` or `⊤` when its quantifiers range over the translations of a family `N` of poset
names closed under the automorphisms of the preorder, and the names assigned to its variables are
fixed by the induced automorphisms of the completion. -/
theorem truth_image_relabel_eq_bot_or_eq_top {N : Set (PName.{u, w} P)}
    (hN : ∀ π : P ≃o P, Set.MapsTo (PName.map π) N N) (φ : Language.set.BoundedFormula α n)
    {v : α → PName.relabel e '' N} {xs : Fin n → PName.relabel e '' N}
    (hv : ∀ π a, (v a).val.map (e.orderIsoOfOrderIso e π) = v a)
    (hxs : ∀ π i, (xs i).val.map (e.orderIsoOfOrderIso e π) = xs i) :
    BName.truth (PName.relabel e '' N) φ v xs = ⊥ ∨
      BName.truth (PName.relabel e '' N) φ v xs = ⊤ := by
  refine hP.truth_eq_bot_or_eq_top e (fun π ↦ ?_) φ hv hxs
  rintro _ ⟨τ, hτ, rfl⟩
  exact ⟨τ.map π, hN π hτ, (PName.map_relabel_orderIsoOfOrderIso e e π τ).symm⟩

/-- In the completion of a weakly homogeneous preorder, over the full Boolean-valued universe, the
Boolean value of a formula of set theory whose variables are assigned canonical names of pre-sets
is `⊥` or `⊤`. -/
theorem truth_univ_toBName_eq_bot_or_eq_top (φ : Language.set.BoundedFormula α n)
    (x : α → PSet.{w}) (y : Fin n → PSet.{w}) :
    BName.truth (Set.univ : Set (BName.{v, w} B)) φ (fun a ↦ ⟨(x a).toBName, Set.mem_univ _⟩)
        (fun i ↦ ⟨(y i).toBName, Set.mem_univ _⟩) = ⊥ ∨
      BName.truth (Set.univ : Set (BName.{v, w} B)) φ (fun a ↦ ⟨(x a).toBName, Set.mem_univ _⟩)
        (fun i ↦ ⟨(y i).toBName, Set.mem_univ _⟩) = ⊤ :=
  hP.truth_eq_bot_or_eq_top e (fun _ ↦ Set.mapsTo_univ _ _) φ
    (fun _ _ ↦ BName.map_toBName (map_top _) _) fun _ _ ↦ BName.map_toBName (map_top _) _

/-! ### Weak homogeneity and the forcing relation -/

omit e

variable {N : Set (PName.{u, w} P)}

/-- In a weakly homogeneous preorder, a formula of set theory whose quantifiers range over a family
`N` of poset names closed under the automorphisms of the preorder, and whose variables are assigned
names fixed by them, is forced at every condition, or its negation is. In particular a weakest
condition, when there is one, decides it. -/
theorem forall_forces_or_forall_forces_not (hN : ∀ π : P ≃o P, Set.MapsTo (PName.map π) N N)
    (φ : Language.set.BoundedFormula α n) {v : α → N} {xs : Fin n → N}
    (hv : ∀ (π : P ≃o P) a, (v a).val.map π = v a)
    (hxs : ∀ (π : P ≃o P) i, (xs i).val.map π = xs i) :
    (∀ p, PName.Forces N φ v xs p) ∨ ∀ p, PName.Forces N φ.not v xs p := by
  -- Forcing compares with the Boolean value of `φ` in the regular completion, which is `⊥` or `⊤`
  -- since the translated parameters are fixed by the induced automorphisms.
  have hfix (τ : N) (hτ : ∀ π : P ≃o P, τ.val.map π = τ) (π : P ≃o P) :
      (Set.imageFactorization (PName.relabel regularCompletionMap) N τ).val.map
        (regularCompletionMap.orderIsoOfOrderIso regularCompletionMap π) =
        Set.imageFactorization (PName.relabel regularCompletionMap) N τ :=
    (PName.map_relabel_orderIsoOfOrderIso _ _ π _).trans (congrArg _ (hτ π))
  obtain h | h := hP.truth_image_relabel_eq_bot_or_eq_top regularCompletionMap hN φ
    (v := Set.imageFactorization _ N ∘ v) (xs := Set.imageFactorization _ N ∘ xs)
    (fun π a ↦ hfix (v a) (hv · a) π) fun π i ↦ hfix (xs i) (hxs · i) π
  · refine Or.inr fun p ↦ (PName.forces_not φ).2 fun q _ hq ↦ regularCompletionMap.ne_bot q ?_
    rwa [regularCompletionMap.forces_iff_le_truth, h, le_bot_iff] at hq
  · exact Or.inl fun p ↦ (regularCompletionMap.forces_iff_le_truth φ v xs).2 (h ▸ le_top)

/-- In a weakly homogeneous preorder, a formula of set theory forced at some condition is forced at
every condition, when its quantifiers range over a family `N` of poset names closed under the
automorphisms of the preorder and the names assigned to its variables are fixed by them. -/
theorem forces_of_forces (hN : ∀ π : P ≃o P, Set.MapsTo (PName.map π) N N)
    {φ : Language.set.BoundedFormula α n} {v : α → N} {xs : Fin n → N}
    (hv : ∀ (π : P ≃o P) a, (v a).val.map π = v a)
    (hxs : ∀ (π : P ≃o P) i, (xs i).val.map π = xs i)
    {p : P} (h : PName.Forces N φ v xs p) (q : P) : PName.Forces N φ v xs q :=
  ((hP.forall_forces_or_forall_forces_not hN φ hv hxs).resolve_right fun h' ↦
    (PName.forces_not φ).1 (h' p) p le_rfl h) q

end IsWeaklyHomogeneous

/-- In a weakly homogeneous partial order with a weakest condition, a formula of set theory whose
quantifiers range over all poset names and whose variables are assigned canonical names of pre-sets
is forced at every condition, or its negation is. -/
theorem IsWeaklyHomogeneous.forall_forces_univ_toPName_or_forall_forces_not {P : Type u}
    [PartialOrder P] [OrderTop P] (hP : IsWeaklyHomogeneous P) {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α n) (x : α → PSet.{w}) (y : Fin n → PSet.{w}) :
    (∀ p, PName.Forces (Set.univ : Set (PName.{u, w} P)) φ
        (fun a ↦ ⟨(x a).toPName, Set.mem_univ _⟩) (fun i ↦ ⟨(y i).toPName, Set.mem_univ _⟩) p) ∨
      ∀ p, PName.Forces (Set.univ : Set (PName.{u, w} P)) φ.not
        (fun a ↦ ⟨(x a).toPName, Set.mem_univ _⟩) (fun i ↦ ⟨(y i).toPName, Set.mem_univ _⟩) p :=
  hP.forall_forces_or_forall_forces_not (fun _ ↦ Set.mapsTo_univ _ _) φ
    (fun π _ ↦ PName.map_toPName (map_top π) _) fun π _ ↦ PName.map_toPName (map_top π) _

end TauCeti.Forcing
