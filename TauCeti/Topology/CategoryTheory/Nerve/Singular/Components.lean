/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Nerve.Singular.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Components of the diagonal singular nerve

Vertices are objects. A morphism gives an edge by taking a constant path, and
any edge gives a morphism by evaluation. Thus any invariant of objects that is
constant on morphisms descends to connected components.
-/

@[expose] public section

noncomputable section

open CategoryTheory SimplexCategory

open scoped Simplicial

namespace TauCeti.SingularNerve

variable {C D : Type} [Category.{0} C] [Category.{0} D]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]

/-- A string of morphisms determines a constant singular family of strings. -/
def constantString {n : ℕ} (x : Fin (n + 1) ⥤ C) : NerveSimplex C ⦋n⦌ where
  obj := x.obj
  hom h _ := x.map (homOfLE h)
  continuous _ := continuous_const
  hom_id i _ := x.map_id i
  hom_comp h g _ := x.map_comp (homOfLE h) (homOfLE g)

/-- The vertex corresponding to an object. -/
def nerveVertex (X : C) : (topNerve C) _⦋0⦌ :=
  constantString (ComposableArrows.mk₀ X)

/-- The object of a vertex. -/
def vertexObj (x : (topNerve C) _⦋0⦌) : C :=
  (x : NerveSimplex C ⦋0⦌).obj 0

@[simp]
lemma vertexObj_nerveVertex (X : C) : vertexObj (nerveVertex X) = X := rfl

lemma NerveSimplex.ext_zero {x y : NerveSimplex C ⦋0⦌} (h : x.obj 0 = y.obj 0) : x = y := by
  have he : x.obj = y.obj := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h
  cases x with
  | mk X f _ hf _ =>
    cases y with
    | mk Y g _ hg _ =>
      change X = Y at he
      subst Y
      apply NerveSimplex.ext
      · rfl
      · apply heq_of_eq
        funext i j h t
        obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
        exact (hf _ t).trans (hg _ t).symm

@[simp]
lemma nerveVertex_vertexObj (x : (topNerve C) _⦋0⦌) : nerveVertex (vertexObj x) = x :=
  NerveSimplex.ext_zero rfl

/-- Vertices of the topological nerve are precisely objects. -/
def vertexEquiv (C : Type) [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] :
    (topNerve C) _⦋0⦌ ≃ C where
  toFun := vertexObj
  invFun := nerveVertex
  left_inv := nerveVertex_vertexObj
  right_inv := vertexObj_nerveVertex

@[simp]
lemma topNerveMap_nerveVertex (F : C ⥤ D)
    (hF : ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ F.map f) (X : C) :
    (topNerveMap F hF).app _ (nerveVertex X) = nerveVertex (F.obj X) :=
  (vertexEquiv D).injective rfl

/-- The edge associated to a morphism by the constant singular family. -/
def nerveEdge {X Y : C} (f : X ⟶ Y) : (topNerve C).Edge (nerveVertex X) (nerveVertex Y) where
  edge := constantString (ComposableArrows.mk₁ f)
  src_eq := (vertexEquiv C).injective rfl
  tgt_eq := (vertexEquiv C).injective rfl

/-- Evaluate an edge at a point of the geometric interval. -/
def nerveEdgeHom {x y : (topNerve C) _⦋0⦌} (e : (topNerve C).Edge x y) :
    vertexObj x ⟶ vertexObj y := by
  obtain ⟨a, rfl, rfl⟩ := e
  exact (a : NerveSimplex C ⦋1⦌).hom (show (0 : Fin 2) ≤ 1 by decide)
    (Classical.arbitrary _)

/-- Descent of any invariant of objects constant on every morphism. -/
def nerveComponentLift {A : Type*} (p : C → A)
    (h : ∀ {X Y : C}, (X ⟶ Y) → p X = p Y) : SSet.π₀ (topNerve C) → A :=
  SSet.π₀.lift (fun x ↦ p (vertexObj x)) (fun _ _ e ↦ h (nerveEdgeHom e))

@[simp]
lemma nerveComponentLift_mk {A : Type*} (p : C → A)
    (h : ∀ {X Y : C}, (X ⟶ Y) → p X = p Y) (X : C) :
    nerveComponentLift p h (SSet.π₀.mk (nerveVertex X)) = p X := rfl

/-- A category with exactly one object and one endomorphism gives a singleton
in every simplicial degree. In particular this applies at the empty family. -/
theorem topNerve_trivial (C : Type) [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    [Nonempty C] [Subsingleton C] [∀ X Y : C, Subsingleton (X ⟶ Y)]
    (d : SimplexCategoryᵒᵖ) :
    Nonempty ((topNerve C).obj d) ∧ Subsingleton ((topNerve C).obj d) := by
  change Nonempty (NerveSimplex C d.unop) ∧ Subsingleton (NerveSimplex C d.unop)
  constructor
  · obtain ⟨X⟩ := ‹Nonempty C›
    exact ⟨{
      obj := fun _ ↦ X
      hom := fun _ _ ↦ 𝟙 X
      continuous := fun _ ↦ continuous_const
      hom_id := fun _ _ ↦ rfl
      hom_comp := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩
  · constructor
    rintro ⟨X, f, _, _, _⟩ ⟨Y, g, _, _, _⟩
    obtain rfl : X = Y := Subsingleton.elim _ _
    obtain rfl : @f = @g := Subsingleton.elim _ _
    rfl

end TauCeti.SingularNerve

end

end
