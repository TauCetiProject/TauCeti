/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Simple.Classes
public import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Two types of isomorphism classes of simple representations

Let `k` be a ring and `G` a monoid. The isomorphism classes of simple objects of `FDRep k G` form
the type `TauCeti.SimpleFDRepClasses k G`, the skeleton of the full subcategory of simple objects,
and the type `TauCeti.SimpleClasses (FDRep k G)`, a subtype of the skeleton of the whole category.
This file identifies the two types.

## Main definitions

* `TauCeti.SimpleFDRepClasses.equivSimpleClasses`: the bijection between `SimpleFDRepClasses k G`
  and `SimpleClasses (FDRep k G)` that maps the class of a simple object to its class.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.SimpleFDRepClasses

variable {k : Type u} {G : Type v} [Ring k] [Monoid G]

/-- The two types of isomorphism classes of simple representations are the same: the class of a
simple object in the skeleton of the simple objects corresponds to its class in the skeleton of all
objects. -/
noncomputable def equivSimpleClasses : SimpleFDRepClasses k G ≃ SimpleClasses (FDRep k G) where
  toFun := lift (fun X _ ↦ SimpleClasses.classOf X) fun X Y _ _ h ↦
    (SimpleClasses.classOf_eq_iff_nonempty_iso X Y).2 h
  invFun S := mk S.repr
  left_inv c := by
    induction c using ind with
    | h X _ => rw [lift_mk, mk_eq_mk_iff]; exact ⟨SimpleClasses.classOfReprIso X⟩
  right_inv S := by rw [lift_mk, SimpleClasses.classOf_repr]

@[simp]
theorem equivSimpleClasses_mk (X : FDRep k G) [Simple X] :
    equivSimpleClasses (mk X) = SimpleClasses.classOf X := by
  simp [equivSimpleClasses]

@[simp]
theorem equivSimpleClasses_symm_classOf (X : FDRep k G) [Simple X] :
    equivSimpleClasses.symm (SimpleClasses.classOf X) = mk X := by
  rw [Equiv.symm_apply_eq, equivSimpleClasses_mk]

end TauCeti.SimpleFDRepClasses
