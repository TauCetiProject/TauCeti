/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Skeletal
public import TauCeti.RepresentationTheory.Induction.LiesOver
public import TauCeti.RepresentationTheory.Simple.Basic

/-!
# The isomorphism classes of the simple representations lying over a constituent

Fix a homomorphism `φ : N →* H` and an `N`-representation `V`.  The simple objects of `FDRep k H`
lying over `V` along `φ` (`FDRep.LiesOver`) span a full subcategory, and this file names its
skeleton: the isomorphism classes of those representations, written `Irr(H ∣ V)` in the literature.

The type needs no new device. Whereas `TauCeti.SimpleClasses (FDRep k H)` is realized as the
simple part of the ambient skeleton `Skeleton (FDRep k H)`, `TauCeti.SimpleFDRepClassesOver` is the
skeleton of the full subcategory cut out by the conjunction of simplicity with `FDRep.LiesOver`,
so the constructions of `TauCeti.CategoryTheory.Skeletal` apply directly.
The classes come with the constructor `mk`, the comparison `mk_eq_mk_iff`, the eliminator `ind`,
the lift `lift` of an isomorphism-invariant function, and the injection `toSimpleClasses` that
forgets the constituent.

## Main definitions

* `TauCeti.simpleLiesOver`: being a simple representation lying over a fixed constituent, as a
  property of objects of `FDRep k H`.
* `TauCeti.SimpleFDRepClassesOver`: the isomorphism classes of those representations, `Irr(H ∣ V)`.

## Main statements

* `TauCeti.SimpleFDRepClassesOver.mk_eq_mk_iff`: two representations lying over `V` have the same
  class exactly when they are isomorphic.
* `TauCeti.SimpleFDRepClassesOver.toSimpleClasses_injective`: the classes over `V` inject into
  all simple-object classes, so no information is lost by remembering the constituent.
-/

public section

open CategoryTheory

attribute [local instance] isIsomorphicSetoid

universe u v w

namespace TauCeti

section Classes

variable {k : Type u} {N : Type v} {H : Type w} [Field k] [Group N] [Group H]

/-- Being a **simple representation lying over `V`** along `φ : N →* H`, as a property of objects
of `FDRep k H`: the property whose full subcategory has `Irr(H ∣ V)` as its skeleton. -/
def simpleLiesOver (φ : N →* H) (V : FDRep k N) : ObjectProperty (FDRep k H) :=
  fun U => Simple U ∧ U.LiesOver φ V

variable {φ : N →* H} {V : FDRep k N}

/-- An object has the property `TauCeti.simpleLiesOver φ V` exactly when it is simple and lies
over `V` along `φ`. -/
@[simp]
theorem simpleLiesOver_iff (U : FDRep k H) :
    simpleLiesOver φ V U ↔ Simple U ∧ U.LiesOver φ V :=
  (Iff.rfl)

/-- **The isomorphism classes of the simple representations lying over a fixed constituent**,
written `Irr(H ∣ V)` in the literature: the skeleton of the full subcategory of `FDRep k H` they
span.  It is the indexing type of the Clifford correspondence
`FDRep.cliffordCorrespondence`. -/
def SimpleFDRepClassesOver (φ : N →* H) (V : FDRep k N) : Type _ :=
  Skeleton (ObjectProperty.FullSubcategory (simpleLiesOver φ V))

namespace SimpleFDRepClassesOver

/-- The class of a simple representation lying over `V`. -/
def mk (U : FDRep k H) [hU : Simple U] (h : U.LiesOver φ V) : SimpleFDRepClassesOver φ V :=
  toSkeleton (⟨U, hU, h⟩ : ObjectProperty.FullSubcategory (simpleLiesOver φ V))

/-- Two simple representations lying over `V` have the same class exactly when they are
isomorphic. -/
@[simp]
theorem mk_eq_mk_iff (U U' : FDRep k H) [Simple U] [Simple U']
    (h : U.LiesOver φ V) (h' : U'.LiesOver φ V) : mk U h = mk U' h' ↔ Nonempty (U ≅ U') :=
  ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso (simpleLiesOver φ V) _ _

/-- To prove a property of every class over `V`, it suffices to prove it on the class of each
simple representation lying over `V`. -/
@[elab_as_elim]
theorem ind {motive : SimpleFDRepClassesOver φ V → Prop}
    (h : ∀ (U : FDRep k H) (hU : Simple U) (hlies : U.LiesOver φ V),
      motive (mk U (hU := hU) hlies))
    (c : SimpleFDRepClassesOver φ V) : motive c :=
  Quotient.ind (fun U ↦ h U.obj U.property.1 U.property.2) c

/-- Define a function on the classes over `V` from a function on simple representations lying over
`V` that is invariant under isomorphism. -/
noncomputable def lift {α : Sort*} (f : ∀ (U : FDRep k H) [Simple U], U.LiesOver φ V → α)
    (hf : ∀ (U U' : FDRep k H) [Simple U] [Simple U'] (h : U.LiesOver φ V)
      (h' : U'.LiesOver φ V), Nonempty (U ≅ U') → f U h = f U' h') :
    SimpleFDRepClassesOver φ V → α :=
  ObjectProperty.skeletonLift _ (fun U ↦ @f U.obj U.property.1 U.property.2)
    fun U U' e ↦ @hf U.obj U'.obj U.property.1 U'.property.1 U.property.2 U'.property.2 e

@[simp]
theorem lift_mk {α : Sort*} {f : ∀ (U : FDRep k H) [Simple U], U.LiesOver φ V → α} {hf}
    (U : FDRep k H) [Simple U] (h : U.LiesOver φ V) : lift f hf (mk U h) = f U h :=
  ObjectProperty.skeletonLift_toSkeleton _ _

/-- Forgetting the constituent: the class of a simple representation lying over `V`, read as a
class of simple representations. -/
noncomputable def toSimpleClasses :
    SimpleFDRepClassesOver φ V → SimpleClasses (FDRep k H) :=
  lift (fun U _ _ ↦ SimpleClasses.classOf U)
    fun U U' _ _ _ _ e ↦ (SimpleClasses.classOf_eq_iff_nonempty_iso U U').mpr e

@[simp]
theorem toSimpleClasses_mk (U : FDRep k H) [Simple U] (h : U.LiesOver φ V) :
    toSimpleClasses (mk U h) = SimpleClasses.classOf U :=
  lift_mk (f := fun U _ _ ↦ SimpleClasses.classOf U) U h

/-- **Forgetting the constituent is injective**: the classes over `V` are a subfamily of all
simple-object classes, not a quotient of one. -/
theorem toSimpleClasses_injective :
    Function.Injective (toSimpleClasses (φ := φ) (V := V)) := by
  intro a
  induction a using ind with
  | _ U hU hlies =>
  intro b
  induction b using ind with
  | _ U' hU' hlies' =>
  intro hab
  rw [toSimpleClasses_mk, toSimpleClasses_mk, SimpleClasses.classOf_eq_iff_nonempty_iso] at hab
  exact (mk_eq_mk_iff U U' hlies hlies').mpr hab

end SimpleFDRepClassesOver

end Classes

end TauCeti
