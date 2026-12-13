/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Hom.CompleteLattice
public import TauCeti.SetTheory.Forcing.BName.Check
public import TauCeti.SetTheory.Forcing.BName.Truth

/-!
# Mapping the weights of Boolean-weighted names

A map `f : B → C` of truth values acts on Boolean-weighted names by applying `f` to the weights of
all children, recursively: `x.map f` has the same tree of children as `x`, the child of weight `b`
now carrying the weight `f b`. This is how an automorphism of a complete Boolean algebra acts on
the Boolean-valued universe of set theory, and how a forcing automorphism of a preorder of
conditions acts on Boolean names once it is extended to the completion.

When `f` preserves arbitrary suprema and infima and Heyting implication, in particular when `f`
is an order isomorphism of frames or a complete homomorphism of complete Boolean algebras, the
Boolean values are equivariant: Boolean equality and membership of the mapped names are the
images of those of the original names, and so is the Boolean value of every formula of set
theory, once the domain of the quantifiers is replaced by a domain onto which the original one
is mapped. Canonical names of pre-sets are fixed by every map preserving `⊤`.

## Main declarations

* `TauCeti.Forcing.BName.map`: the action of a map of truth values on names.
* `TauCeti.Forcing.BName.val_map`: valuation of a mapped name, at the preimage of a set of truth
  values.
* `TauCeti.Forcing.BName.map_toBName`: canonical names are fixed.
* `TauCeti.Forcing.BName.eqVal_map`, `TauCeti.Forcing.BName.memVal_map`: equivariance of Boolean
  equality and membership.
* `TauCeti.Forcing.BName.truth_map`: equivariance of the Boolean value of formulas.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1 (automorphisms of `V^B`).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (automorphisms
  of complete Boolean algebras acting on `V^B`).
-/

public section

universe v v' v'' w

namespace TauCeti.Forcing.BName

open FirstOrder Language

variable {B : Type v} {C : Type v'} {E : Type v''}

/-- The name obtained from `x` by applying `f` to the weights of all its children, recursively:
the child of weight `b` carries the weight `f b`. -/
def map (f : B → C) : BName.{v, w} B → BName.{v', w} C
  | mk ι c wt => mk ι (fun i ↦ map f (c i)) fun i ↦ f (wt i)

@[simp]
theorem map_mk (f : B → C) (ι : Type w) (c : ι → BName.{v, w} B) (wt : ι → B) :
    (mk ι c wt).map f = mk ι (fun i ↦ (c i).map f) fun i ↦ f (wt i) := by
  rw [map]

/-- The name `x.map f` has the children of `x`, mapped recursively, the child of weight `b`
carrying the weight `f b`. -/
theorem map_def (f : B → C) (x : BName.{v, w} B) :
    x.map f = mk x.Index (fun i ↦ (x.child i).map f) fun i ↦ f (x.weight i) := by
  cases x
  exact map_mk _ _ _ _

@[simp]
theorem map_id (x : BName.{v, w} B) : x.map id = x := by
  induction x with
  | mk ι c wt ih => simp only [map_mk, ih, id]

@[simp]
theorem map_map (f : B → C) (g : C → E) (x : BName.{v, w} B) :
    (x.map f).map g = x.map (g ∘ f) := by
  induction x with
  | mk ι c wt ih => simp only [map_mk, ih, Function.comp_apply]

/-- A mapped name and the original one have the same valuation once a set `U` of truth values is
pulled back along `f`: a child of weight `b` is kept on one side exactly when the child of weight
`f b` is kept on the other. -/
theorem val_map (f : B → C) (U : Set C) (x : BName.{v, w} B) :
    (x.map f).val U = x.val (f ⁻¹' U) := by
  induction x with
  | mk ι c wt ih =>
    rw [map_mk, val_mk, val_mk]
    simp only [ih]
    -- The index types `{i // f (wt i) ∈ U}` and `{i // wt i ∈ f ⁻¹' U}` agree because membership
    -- in a preimage unfolds to membership of the image (`Set.mem_preimage` is proved by `rfl`);
    -- `simp` cannot rewrite it, as the family of children depends on the index type.
    rfl

/-- For an injective map of truth values, in particular an automorphism, the valuation of a
mapped name at the image of a set of truth values is the valuation of the original name. -/
theorem val_map_image {f : B → C} (hf : f.Injective) (U : Set B) (x : BName.{v, w} B) :
    (x.map f).val (f '' U) = x.val U := by
  rw [val_map, hf.preimage_image]

/-- A map preserving `⊤` fixes the canonical name of every pre-set. -/
@[simp]
theorem map_toBName [Top B] [Top C] {f : B → C} (hf : f ⊤ = ⊤) (x : PSet.{w}) :
    (x.toBName : BName.{v, w} B).map f = x.toBName := by
  induction x with
  | mk α A ih =>
    rw [PSet.toBName_mk, map_mk, PSet.toBName_mk]
    simp only [ih, hf]

/-! ### Equivariance of Boolean values -/

section Frame

variable [Order.Frame B] [Order.Frame C] {F : Type*} [FunLike F B C]
  [CompleteLatticeHomClass F B C] [HeytingHomClass F B C] (f : F)

/-- Boolean equality of mapped names is the image of Boolean equality, for a map preserving
arbitrary suprema and infima and Heyting implication. -/
@[simp]
theorem eqVal_map (x y : BName.{v, w} B) : eqVal (x.map f) (y.map f) = f (eqVal x y) := by
  induction x generalizing y with
  | mk ι cx wx ih =>
    cases y
    simp only [map_mk, eqVal_mk_mk, ih, map_inf, map_iInf, map_iSup, map_himp]

/-- Boolean membership of mapped names is the image of Boolean membership, for a map preserving
arbitrary suprema and infima and Heyting implication. -/
@[simp]
theorem memVal_map (x y : BName.{v, w} B) : memVal (x.map f) (y.map f) = f (memVal x y) := by
  cases y
  simp only [map_mk, memVal_mk, eqVal_map, map_iSup, map_inf]

variable {α : Type*} {n : ℕ}

/-- The Boolean value of a formula is equivariant, for a map `f` of truth values preserving
arbitrary suprema and infima and Heyting implication: if `g` maps the domain `D` onto the domain
`D'` and sends each name to its image under `f`, then the value over `D'` of a formula, with the
images of the original names assigned to its variables, is the image of its value over `D`. -/
theorem truth_map {D : Set (BName.{v, w} B)} {D' : Set (BName.{v', w} C)} {g : D → D'}
    (hg : Function.Surjective g) (hgf : ∀ d, (g d).val = d.val.map f)
    (φ : Language.set.BoundedFormula α n) (v : α → D) (xs : Fin n → D) :
    truth D' φ (g ∘ v) (g ∘ xs) = f (truth D φ v xs) := by
  have h {m : ℕ} (ys : Fin m → D) (x : α ⊕ Fin m) :
      (Sum.elim (g ∘ v) (g ∘ ys) x).val = (Sum.elim v ys x).val.map f := by
    cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hgf]
  induction φ with
  | falsum => simp only [truth_falsum, map_bot]
  | equal => simp only [truth_equal, h, eqVal_map]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    simp only [truth_rel, h, memVal_map]
  | imp _ _ ih₁ ih₂ => simp only [truth_imp, ih₁, ih₂, map_himp]
  | all _ ih =>
    rw [truth_all, truth_all, map_iInf, ← hg.iInf_comp]
    simp only [← ih, Fin.comp_snoc]

end Frame

end TauCeti.Forcing.BName
