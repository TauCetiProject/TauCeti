/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.TopologicalSimplex

/-!
# The diagonal singular nerve

For a small category with a discrete set of objects and topological morphism spaces,
an `n`-simplex of `TauCeti.SingularNerve.topNerve` is a string of composable arrows parametrized
continuously by the geometric simplex. We store all composites as well. This allows
reindexing even before checking continuity of composition. The topology of each
morphism space enters through the continuity condition on every parametrized arrow.
-/

@[expose] public section

noncomputable section

open CategoryTheory SimplexCategory

open scoped Simplicial

namespace TauCeti.SingularNerve

variable (C : Type) [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- A singular simplex of the nerve, with object tuple independent of the parameter. -/
structure NerveSimplex (d : SimplexCategory) where
  /-- The objects of the string. -/
  obj : Fin (d.len + 1) → C
  /-- The arrow from position `i` to position `j`. -/
  hom : ∀ {i j}, i ≤ j → toTop₀.obj d → (obj i ⟶ obj j)
  /-- Every arrow depends continuously on the geometric parameter. -/
  continuous : ∀ {i j} (h : i ≤ j), Continuous (hom h)
  /-- An empty composite is the identity. -/
  hom_id : ∀ i t, hom (le_refl i) t = 𝟙 (obj i)
  /-- Concatenation is pointwise composition. -/
  hom_comp : ∀ {i j k} (h : i ≤ j) (g : j ≤ k) t, hom (h.trans g) t = hom h t ≫ hom g t

variable {C} {D E : Type} [Category.{0} D] [Category.{0} E]
  [∀ X Y : D, TopologicalSpace (X ⟶ Y)] [∀ X Y : E, TopologicalSpace (X ⟶ Y)]

namespace NerveSimplex

variable {d e : SimplexCategory}

/-- Two simplices agree if their objects and arrows agree. -/
lemma ext {x y : NerveSimplex C d} (h : x.obj = y.obj) (k : HEq @x.hom @y.hom) :
    x = y := by
  cases x
  cases y
  cases h
  cases eq_of_heq k
  rfl

/-- Reindex the objects and pull back all arrows along the geometric simplex map. -/
def pull (f : d ⟶ e) (x : NerveSimplex C e) : NerveSimplex C d where
  obj i := x.obj (f i)
  hom h t := x.hom (f.toOrderHom.monotone h) (toTop₀.map f t)
  continuous _ := (x.continuous _).comp (toTop₀.map f).hom.continuous
  hom_id _ _ := x.hom_id _ _
  hom_comp _ _ _ := x.hom_comp _ _ _

/-- Apply a functor continuous on each morphism space. -/
def push (F : C ⥤ D) (hF : ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ F.map f)
    (x : NerveSimplex C d) : NerveSimplex D d where
  obj i := F.obj (x.obj i)
  hom h t := F.map (x.hom h t)
  continuous h := (hF _ _).comp (x.continuous h)
  hom_id i t := by rw [x.hom_id, F.map_id]
  hom_comp h g t := by rw [x.hom_comp h g, F.map_comp]

end NerveSimplex

/-- The diagonal of the singular nerve for a category with topological morphisms. -/
def topNerve (C : Type) [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] :
    SSet.{0} where
  obj d := NerveSimplex C d.unop
  map f := ↾fun x ↦ x.pull f.unop
  map_id d := by
    ext x
    apply NerveSimplex.ext
    · rfl
    apply heq_of_eq
    funext i j h t
    change x.hom h (toTop₀.map (𝟙 d.unop) t) = x.hom h t
    rw [toTop₀.map_id]
    rfl
  map_comp {d e a} f g := by
    ext x
    apply NerveSimplex.ext
    · rfl
    apply heq_of_eq
    funext i j h t
    change x.hom ((g.unop ≫ f.unop).toOrderHom.monotone h) (toTop₀.map (g.unop ≫ f.unop) t) = _
    rw [toTop₀.map_comp]
    rfl

/-- The map of nerves induced by a functor continuous on morphisms. -/
def topNerveMap (F : C ⥤ D) (hF : ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ F.map f) :
    topNerve C ⟶ topNerve D where
  app _ := ↾fun x ↦ NerveSimplex.push F hF x
  naturality _ _ _ := rfl

@[simp]
lemma topNerveMap_id : topNerveMap (𝟭 C) (fun _ _ ↦ continuous_id) = 𝟙 (topNerve C) :=
  rfl

lemma topNerveMap_comp (F : C ⥤ D) (G : D ⥤ E)
    (hF : ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ F.map f)
    (hG : ∀ X Y : D, Continuous fun f : X ⟶ Y ↦ G.map f) :
    topNerveMap (F ⋙ G) (fun _ _ ↦ (hG _ _).comp (hF _ _)) =
      topNerveMap F hF ≫ topNerveMap G hG :=
  rfl

end TauCeti.SingularNerve

end

end
