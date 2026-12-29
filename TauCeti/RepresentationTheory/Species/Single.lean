/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Comma
public import TauCeti.RepresentationTheory.Species.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero

/-!
# Representations of a one-arrow species

We use `false` for the source and `true` for the target. For a species supported on
this arrow, the general representation category is equivalent to the comma category
of its tensor functor, as used in `TauCeti.RepresentationTheory.Species.Reflection`.
The comparison preserves the source and target dimensions in that order.
Both functors and the equivalences compute on objects so that the formulas for the
structure maps and morphisms typecheck with their original endpoints.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*,
Definitions 3.1 and 7.2 (arXiv:1109.2107v1, Definitions 2.1 and 6.2).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.Species

/-- A species on two vertices, with the given bimodule on `false → true` and zero
bimodules on the other ordered pairs. -/
@[expose, implicit_reducible]
def Arrow.singleSpecies (A : Arrow.{u}) (h : A.FiniteLeft) (hr : A.FiniteRight) :
    Species.{u} Bool where
  D := fun
    | false => A.right
    | true => A.left
  M := fun
    | false, true => A.carrier
    | _, _ => PUnit
  divisionRing i := by cases i <;> infer_instance
  addCommGroup i j := by cases i <;> cases j <;> infer_instance
  leftModule i j := by cases i <;> cases j <;> infer_instance
  rightModule i j := by cases i <;> cases j <;> infer_instance
  commute i j := by cases i <;> cases j <;> infer_instance
  finiteLeft i j := by
    cases i <;> cases j <;> first | exact A.finiteLeft_def.mp h | infer_instance
  finiteRight i j := by
    cases i <;> cases j <;> first | exact A.finiteRight_def.mp hr | infer_instance

variable (S : Species.{u} Bool)

/-- Retain the source and target spaces and the structure map on `false → true`. -/
@[expose, implicit_reducible, simps obj_left obj_right obj_hom map_left map_right]
def toArrowComma : S.Rep ⥤ Comma (S.tensor false true) (𝟭 _) where
  obj X := ⟨X.obj false, X.obj true, X.hom (false, true)⟩
  map f := ⟨f.hom false, f.hom true, S.comm f false true⟩
  map_id _ := Comma.hom_ext _ _ rfl rfl
  map_comp _ _ := Comma.hom_ext _ _ rfl rfl

/-- Interpret a comma object as a representation by using zero structure maps on
the other pairs of vertices. -/
@[expose, implicit_reducible]
def fromArrowComma : Comma (S.tensor false true) (𝟭 _) ⥤ S.Rep where
  obj X := S.repMk
    (fun
      | false => X.left
      | true => X.right)
    (fun
      | false, true => X.hom
      | _, _ => 0)
  map f := S.homMk
    (fun
      | false => f.left
      | true => f.right)
    (by
      intro i j
      cases i <;> cases j
      all_goals first | exact f.w | exact comp_zero.trans zero_comp.symm)
  map_id _ := by
    apply Inserter.hom_ext
    funext i
    cases i <;> rfl
  map_comp _ _ := by
    apply Inserter.hom_ext
    funext i
    cases i <;> rfl

@[simp]
theorem fromArrowComma_obj_obj_false (X : Comma (S.tensor false true) (𝟭 _)) :
    (S.fromArrowComma.obj X).obj false = X.left := (rfl)

@[simp]
theorem fromArrowComma_obj_obj_true (X : Comma (S.tensor false true) (𝟭 _)) :
    (S.fromArrowComma.obj X).obj true = X.right := (rfl)

@[simp]
theorem fromArrowComma_obj_hom_false_true (X : Comma (S.tensor false true) (𝟭 _)) :
    (S.fromArrowComma.obj X).hom (false, true) = X.hom := (rfl)

@[simp]
theorem fromArrowComma_obj_hom_of_ne (X : Comma (S.tensor false true) (𝟭 _))
    (i j : Bool) (h : (i, j) ≠ (false, true)) :
    (S.fromArrowComma.obj X).hom (i, j) = 0 := by
  cases i <;> cases j <;> first | rfl | exact (h rfl).elim

@[simp]
theorem fromArrowComma_map_hom_false {X Y : Comma (S.tensor false true) (𝟭 _)} (f : X ⟶ Y) :
    (S.fromArrowComma.map f).hom false = f.left := (rfl)

@[simp]
theorem fromArrowComma_map_hom_true {X Y : Comma (S.tensor false true) (𝟭 _)} (f : X ⟶ Y) :
    (S.fromArrowComma.map f).hom true = f.right := (rfl)

/-- If the other arrow bimodules are zero, reading the `false → true` structure map
is an equivalence with the comma category of the tensor functor. -/
@[expose, implicit_reducible, simps functor inverse]
def singleArrowEquivalence
    (h : ∀ i j, (i, j) ≠ (false, true) → Subsingleton (S.M i j)) :
    S.Rep ≌ Comma (S.tensor false true) (𝟭 _) where
  functor := S.toArrowComma
  inverse := S.fromArrowComma
  unitIso := NatIso.ofComponents (fun X ↦
    Inserter.mkIso (CategoryTheory.Pi.isoMk (fun i ↦ by cases i <;> exact Iso.refl _)) (by
      have hzero (i j : Bool) (hij : (i, j) ≠ (false, true)) :
          IsZero ((S.tensor i j).obj (X.obj i)) := by
        let _ := h i j hij
        apply FGModuleCat.isZero_iff_subsingleton.mpr
        -- Use the subsingleton instance on the underlying balanced tensor product.
        change Subsingleton (BalancedTensorProduct ℤ (S.D i) (S.M i j) (X.obj i))
        infer_instance
      funext p
      obtain ⟨i, j⟩ := p
      cases i <;> cases j
      · exact (hzero false false (by decide)).eq_of_src _ _
      · -- At the retained arrow the unit has identity components on both ends.
        change (S.tensor false true).map (𝟙 (X.obj false)) ≫ X.hom (false, true) =
          X.hom (false, true) ≫ 𝟙 (X.obj true)
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
        exact (Category.comp_id _).symm
      · exact (hzero true false (by decide)).eq_of_src _ _
      · exact (hzero true true (by decide)).eq_of_src _ _)) (by
    intro X Y f
    apply Inserter.hom_ext
    funext i
    cases i
    · exact (Category.comp_id (f.hom false)).trans (Category.id_comp (f.hom false)).symm
    · exact (Category.comp_id (f.hom true)).trans (Category.id_comp (f.hom true)).symm)
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    apply Comma.hom_ext <;> exact Category.id_comp _

/-- The `false → true` tensor functor of the species built from an arrow is the
original tensor functor. -/
@[simp]
theorem Arrow.singleSpecies_tensor (A : Arrow.{u}) (h : A.FiniteLeft) (hr : A.FiniteRight) :
    (A.singleSpecies h hr).tensor false true = A.tensorFunctor h := (rfl)

/-- The general species built from a finite bimodule recovers its comma category. -/
@[expose, implicit_reducible, simps! functor inverse]
def Arrow.singleSpeciesEquivalence (A : Arrow.{u}) (h : A.FiniteLeft) (hr : A.FiniteRight) :
    (A.singleSpecies h hr).Rep ≌ Comma (A.tensorFunctor h) (𝟭 _) :=
  (A.singleSpecies h hr).singleArrowEquivalence fun i j hij ↦ by
    cases i <;> cases j <;> first
      | exact (hij rfl).elim
      | exact (inferInstance : Subsingleton PUnit.{u + 1})

/-- The two comma coordinates are the dimensions of the source and target. -/
@[simp]
theorem dimensionVector_toArrowComma_obj (X : S.Rep) :
    (S.toArrowComma.obj X).dimensionVector =
      (S.dimensionVector X false, S.dimensionVector X true) := by
  apply Prod.ext
  · exact (Comma.dimensionVector_fst (S.toArrowComma.obj X)).trans
      (S.dimensionVector_apply X false).symm
  · exact (Comma.dimensionVector_snd (S.toArrowComma.obj X)).trans
      (S.dimensionVector_apply X true).symm

/-- The equivalence for a finite bimodule reads dimensions in source–target order.
Simplify before projecting the functor to keep the original tensor functor as the
index of the comma category. -/
@[simp↓]
theorem Arrow.dimensionVector_singleSpeciesEquivalence_obj (A : Arrow.{u})
    (h : A.FiniteLeft) (hr : A.FiniteRight) (X : (A.singleSpecies h hr).Rep) :
    ((A.singleSpeciesEquivalence h hr).functor.obj X).dimensionVector =
      ((A.singleSpecies h hr).dimensionVector X false,
        (A.singleSpecies h hr).dimensionVector X true) :=
  (A.singleSpecies h hr).dimensionVector_toArrowComma_obj X

end TauCeti.Species
