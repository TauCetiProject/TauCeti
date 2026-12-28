/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram.ShortExact
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
import TauCeti.Algebra.Homology.Embedding.Restriction.Sequence

/-!
# Exactness of flag totals of K-presheaves

On a finite poset, taking the flag total of an interval diagram of K-presheaves preserves
short exact sequences. All three diagrams are read in the same chain degrees `N - •`.
Even when some complexes have terms above `N`, the result holds for these truncated totals.
This is useful when forming the boundary sequence of virtual complexes, where the third
diagram has a lower top degree than the first two.
-/

public section

open CategoryTheory Limits Opposite ComplexShape TauCeti

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C]
  {S : Type w'} [PartialOrder S] (N : ℤ)
  {D D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)}

@[simp]
theorem intervalDiagramRestrictionMap_zero :
    intervalDiagramRestrictionMap N (0 : D ⟶ D') = 0 := by
  refine NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun x ↦ ?_))
  simp only [intervalDiagramRestrictionMap_app_app, NatTrans.app_zero]
  exact ((embeddingUpIntLE N).restrictionFunctor C).map_zero _ _

variable [HasZeroObject C] [HasFiniteCoproducts C] [HasCoproducts.{w'} C]

@[simp]
theorem intervalDiagramTotalMap_zero :
    intervalDiagramTotalMap N (0 : D ⟶ D') = 0 := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [intervalDiagramTotalMap_app, intervalDiagramRestrictionMap_zero, NatTrans.app_zero,
    IntervalDiagram.totalMap_zero, NatTrans.app_zero]
  exact ((embeddingUpIntLE N).extendFunctor C).map_zero _ _

end TopCat.KPresheaf

namespace CategoryTheory.ShortComplex.ShortExact

open TopCat.KPresheaf

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Abelian C]
  {S : Type w'} [PartialOrder S]
  {D : ShortComplex (IntervalDiagram S (TopCat.KPresheaf (CochainComplex C ℤ) X))}

/-- A short exact sequence of interval diagrams of K-presheaves stays short exact on
reading each value in the chain degrees `N - •` and interchanging the two indices. -/
theorem intervalDiagramRestriction (hD : D.ShortExact) (N : ℤ) :
    (ShortComplex.mk (intervalDiagramRestrictionMap N D.f) (intervalDiagramRestrictionMap N D.g)
      (by rw [← intervalDiagramRestrictionMap_comp, D.zero, intervalDiagramRestrictionMap_zero])
    ).ShortExact := by
  refine shortExact_of_forall_evaluation _ fun K ↦ shortExact_of_forall_evaluation _ fun x ↦ ?_
  refine shortExact_of_iso ?_ (((hD.map_of_exact ((evaluation _ _).obj x)).map_of_exact
    ((evaluation _ _).obj K)).restriction (embeddingUpIntLE N))
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans ((intervalDiagramRestrictionMap_app_app N D.f K x).trans
      (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans ((intervalDiagramRestrictionMap_app_app N D.g K x).trans
      (Category.comp_id _).symm)

/-- **Exactness of the flag total on K-presheaves.** On a finite poset, the maps on
totals induced by a short exact sequence of diagrams form a short exact sequence of
K-presheaves of cochain complexes for any common top degree `N`. -/
theorem intervalDiagramTotal [Finite S] [HasCoproducts.{w'} C] (hD : D.ShortExact) (N : ℤ) :
    (ShortComplex.mk (intervalDiagramTotalMap N D.f) (intervalDiagramTotalMap N D.g)
      (by rw [← intervalDiagramTotalMap_comp, D.zero, intervalDiagramTotalMap_zero])
    ).ShortExact := by
  refine shortExact_of_forall_evaluation _ fun K ↦ ?_
  have hK := (hD.intervalDiagramRestriction N).map_of_exact ((evaluation _ _).obj K)
  refine shortExact_of_iso ?_
    ((IntervalDiagram.shortExact_map_totalFunctor hK).extend (embeddingUpIntLE N))
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans ((intervalDiagramTotalMap_app N D.f K).trans
      (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans ((intervalDiagramTotalMap_app N D.g K).trans
      (Category.comp_id _).symm)

end CategoryTheory.ShortComplex.ShortExact
