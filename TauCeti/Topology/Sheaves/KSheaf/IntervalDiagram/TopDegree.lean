/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram.TopDegree
public import TauCeti.Algebra.Homology.Embedding.Extend

/-!
# Lowering the top degree in flag totals of K-presheaves

The flag total of an interval diagram of K-presheaves is computed using a common upper
bound for all the degrees. A diagram supported strictly below that bound can be read
one degree lower without changing its total. In particular the boundary diagram can use
either the ambient bound or the bound from the virtual dimension of the boundary.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace ComplexShape TauCeti HomologicalComplex

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasFiniteCoproducts C] [HasCoproducts.{w'} C]
  {S : Type w'} [PartialOrder S]
  (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) {N M : ℤ} (h : M + 1 = N)

/-- The projection from the flag total formed in chain degrees `N - •` to the one formed
in degrees `M - •`, for `M + 1 = N`. It kills the internal degree `N` of each flag. -/
def intervalDiagramTotalDrop : intervalDiagramTotal D N ⟶ intervalDiagramTotal D M where
  app K := extendMap (IntervalDiagram.totalDropRowZero (D.flip.obj K) h) (embeddingUpIntLE N) ≫
    (Embedding.extendFunctorCompExtendFunctorIso C (e := embeddingDownAdd 1)
      (e' := embeddingUpIntLE N) (e'' := embeddingUpIntLE M)
      (fun q ↦ by simp only [embeddingDownAdd_f, embeddingUpIntLE_f]; omega)).hom.app _
  naturality K L f := by
    let e := Embedding.extendFunctorCompExtendFunctorIso C (e := embeddingDownAdd 1)
      (e' := embeddingUpIntLE N) (e'' := embeddingUpIntLE M)
      (fun q ↦ by simp only [embeddingDownAdd_f, embeddingUpIntLE_f]; omega)
    exact (IntervalDiagram.totalDropRowZero_commSq h (D.flip.map f) e.hom).w

/-- At `K` the comparison deletes the first row and identifies the two successive
extensions with extension along `q ↦ M - q`. -/
theorem intervalDiagramTotalDrop_app (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotalDrop D h).app K =
      extendMap (IntervalDiagram.totalDropRowZero (D.flip.obj K) h) (embeddingUpIntLE N) ≫
        (Embedding.extendFunctorCompExtendFunctorIso C (e := embeddingDownAdd 1)
          (e' := embeddingUpIntLE N) (e'' := embeddingUpIntLE M)
          (fun q ↦ by simp only [embeddingDownAdd_f, embeddingUpIntLE_f]; omega)).hom.app _ :=
  (rfl)

/-- Lowering the top degree commutes with maps of interval diagrams of K-presheaves. -/
@[reassoc]
theorem intervalDiagramTotalDrop_naturality
    {D D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (f : D ⟶ D') :
    intervalDiagramTotalMap N f ≫ intervalDiagramTotalDrop D' h =
      intervalDiagramTotalDrop D h ≫ intervalDiagramTotalMap M f := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  let e := Embedding.extendFunctorCompExtendFunctorIso C (e := embeddingDownAdd 1)
    (e' := embeddingUpIntLE N) (e'' := embeddingUpIntLE M)
    (fun q ↦ by simp only [embeddingDownAdd_f, embeddingUpIntLE_f]; omega)
  have hf (n : ℤ) : (intervalDiagramRestrictionMap n f).app K =
      Functor.whiskerRight (f.flipApp K) ((embeddingUpIntLE n).restrictionFunctor C) :=
    NatTrans.ext (funext fun i ↦ intervalDiagramRestrictionMap_app_app n f K i)
  simp only [NatTrans.comp_app, intervalDiagramTotalMap_app, hf]
  exact (IntervalDiagram.totalDropRowZero_commSq h (f.flipApp K) e.hom).w

/-- The total is unchanged by lowering the top degree by one when every diagram
value vanishes in the discarded degree. -/
theorem isIso_intervalDiagramTotalDrop (hD : ∀ i K, IsZero (((D.obj i).obj K).X N)) :
    IsIso (intervalDiagramTotalDrop D h) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro K
  rw [intervalDiagramTotalDrop_app]
  have := IntervalDiagram.isIso_totalDropRowZero (D.flip.obj K) h (fun i ↦ hD i K)
  refine IsIso.comp_isIso' (((embeddingUpIntLE N).extendFunctor C).map_isIso _) ?_
  exact ((Embedding.extendFunctorCompExtendFunctorIso C (e := embeddingDownAdd 1)
    (e' := embeddingUpIntLE N) (e'' := embeddingUpIntLE M)
    (fun q ↦ by simp only [embeddingDownAdd_f, embeddingUpIntLE_f]; omega)).app _).isIso_hom

end TopCat.KPresheaf
