/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Nerve.Singular.Basic
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# Simplicial homotopies on the diagonal singular nerve

A natural transformation defines a map from the simplicial cylinder. Its mixed
arrows use postcomposition by a fixed component of the transformation. Thus
continuity of postcomposition suffices here. An equivalence with continuous
action and inverse action on each morphism space induces a weak equivalence
provided composition in the target is separately continuous.
-/

@[expose] public section

noncomputable section

open CategoryTheory SimplexCategory MonoidalCategory HomotopicalAlgebra SSet

open scoped Simplicial SSet.modelCategoryQuillen

namespace TauCeti.SingularNerve

variable {C D : Type} [Category.{0} C] [Category.{0} D]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]

namespace NerveSimplex

variable (A : Fin 2 ⥤ (C ⥤ D))
  (hA : ∀ i, ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ (A.obj i).map f)
  (postD : ∀ X Y Z : D, ∀ f : Y ⟶ Z, Continuous fun g : X ⟶ Y ↦ g ≫ f)

/-- Send a simplex and a monotone choice of functor at each vertex to a simplex.
Use the functor at the source, then the natural transformation at the target. -/
def interpolate {d : SimplexCategory} (x : NerveSimplex C d) (w : Fin (d.len + 1) →o Fin 2) :
    NerveSimplex D d where
  obj i := (A.obj (w i)).obj (x.obj i)
  hom {i j} h t := (A.obj (w i)).map (x.hom h t) ≫
    (A.map (homOfLE (w.monotone h))).app (x.obj j)
  continuous h := (postD _ _ _ _).comp ((hA _ _ _).comp (x.continuous h))
  hom_id i t := by simp [x.hom_id]
  hom_comp {i j k} h g t := by
    rw [x.hom_comp h g, CategoryTheory.Functor.map_comp]
    have eq : homOfLE (w.monotone (h.trans g)) =
        homOfLE (w.monotone h) ≫ homOfLE (w.monotone g) := rfl
    rw [eq, A.map_comp, NatTrans.comp_app]
    simp only [Category.assoc, NatTrans.naturality_assoc]

lemma interpolate_const {d : SimplexCategory} (x : NerveSimplex C d) (i : Fin 2) :
    x.interpolate A hA postD (OrderHom.const _ i) = x.push (A.obj i) (hA i) := by
  apply NerveSimplex.ext
  · rfl
  · apply heq_of_eq
    funext j k h t
    change (A.obj i).map (x.hom h t) ≫ (A.map (𝟙 i)).app (x.obj k) = _
    rw [A.map_id, NatTrans.id_app, Category.comp_id]
    rfl

end NerveSimplex

/-- A natural transformation induces a simplicial homotopy of diagonal nerves. -/
def topNerveHomotopy {F G : C ⥤ D}
    (hF : ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ F.map f)
    (hG : ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ G.map f)
    (postD : ∀ X Y Z : D, ∀ f : Y ⟶ Z, Continuous fun g : X ⟶ Y ↦ g ≫ f)
    (α : F ⟶ G) : Homotopy (topNerveMap F hF) (topNerveMap G hG) := by
  let A : Fin 2 ⥤ (C ⥤ D) := ComposableArrows.mk₁ α
  have hA : ∀ i, ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ (A.obj i).map f := by
    intro i
    fin_cases i
    · exact hF
    · exact hG
  let H : topNerve C ⊗ Δ[1] ⟶ topNerve D :=
    { app := fun _ ↦ ↾fun p ↦
        NerveSimplex.interpolate A hA postD p.1 (stdSimplex.asOrderHom p.2)
      naturality := fun _ _ _ ↦ rfl }
  exact
    { h := H
      h₀ := by
        ext d x
        exact NerveSimplex.interpolate_const A hA postD x 0
      h₁ := by
        ext d x
        exact NerveSimplex.interpolate_const A hA postD x 1
      rel := by
        ext d x
        exact (show False from x.1.property).elim }

/-- Natural transformations from the two composites to identities suffice. -/
theorem topNerveMap_weakEquivalence (F : C ⥤ D) (G : D ⥤ C)
    (hF : ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ F.map f)
    (hG : ∀ X Y : D, Continuous fun f : X ⟶ Y ↦ G.map f)
    (postC : ∀ X Y Z : C, ∀ f : Y ⟶ Z, Continuous fun g : X ⟶ Y ↦ g ≫ f)
    (postD : ∀ X Y Z : D, ∀ f : Y ⟶ Z, Continuous fun g : X ⟶ Y ↦ g ≫ f)
    (u : F ⋙ G ⟶ 𝟭 C) (v : G ⋙ F ⟶ 𝟭 D) :
    WeakEquivalence (topNerveMap F hF) :=
  modelCategoryQuillen.weakEquivalence_of_homotopyEquiv (topNerveMap F hF) (topNerveMap G hG)
    (topNerveHomotopy (F := F ⋙ G) (G := 𝟭 C)
      (fun _ _ ↦ (hG _ _).comp (hF _ _)) (fun _ _ ↦ continuous_id) postC u)
    (topNerveHomotopy (F := G ⋙ F) (G := 𝟭 D)
      (fun _ _ ↦ (hF _ _).comp (hG _ _)) (fun _ _ ↦ continuous_id) postD v)

/-- An equivalence acting by homeomorphisms on morphism spaces gives a weak
equivalence of the diagonal singular nerves. -/
theorem topNerveMap_weakEquivalence_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence]
    (hF : ∀ X Y : C, Continuous fun f : X ⟶ Y ↦ F.map f)
    (hInv : ∀ X Y : C, Continuous fun f : F.obj X ⟶ F.obj Y ↦ F.preimage f)
    (postD : ∀ X Y Z : D, ∀ f : Y ⟶ Z, Continuous fun g : X ⟶ Y ↦ g ≫ f)
    (preD : ∀ X Y Z : D, ∀ f : X ⟶ Y, Continuous fun g : Y ⟶ Z ↦ f ≫ g) :
    WeakEquivalence (topNerveMap F hF) := by
  have postC (X Y Z : C) (f : Y ⟶ Z) : Continuous fun g : X ⟶ Y ↦ g ≫ f := by
    have hc := (hInv X Z).comp ((postD _ _ _ (F.map f)).comp (hF X Y))
    simpa only [Function.comp_def, ← CategoryTheory.Functor.map_comp, Functor.preimage_map]
      using hc
  exact topNerveMap_weakEquivalence F F.inv hF
    (fun X Y ↦ (hInv _ _).comp ((preD _ _ _ (F.objObjPreimageIso X).hom).comp
      (postD _ _ _ (F.objObjPreimageIso Y).inv))) postC postD
    F.asEquivalence.unitIso.inv F.asEquivalence.counitIso.hom

end TauCeti.SingularNerve

end

end
