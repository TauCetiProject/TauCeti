/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Cofinal
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology

/-!
# Čech hypercohomology from arbitrary small covers, and finite covers of compact spaces

The Čech hypercohomology `TauCeti.Topology.cechHypercohomology X A n` of presheaves of complexes
on a topological space `X` is the colimit over the point-neighborhood covers of `X` of the
cohomology of total Čech complexes. Every `u`-small open cover `U` of `X` is refined by a
point-neighborhood cover, so it has a canonical map `toCechHypercohomology A n U hU` from the
cohomology of its total Čech complex to `TauCeti.Topology.cechHypercohomology X A n`, natural in the
presheaf and with respect to refinements, and independent of the chosen refinement.

On a compact space, the finite indexed covers `TauCeti.Topology.FiniteOpenCover X` form another
cofinal system of covers. The colimit over them of the cohomology of total Čech complexes is
canonically isomorphic to the Čech hypercohomology (`finiteCechHypercohomologyIso`), compatibly
with the maps from every small open cover. No separation axiom is assumed. These are the
hypercohomology forms of `TauCeti.Topology.toCechCohomology` and
`TauCeti.Topology.finiteCechCohomologyIso`.

## Main definitions

* `TauCeti.Topology.toCechHypercohomology A n U hU`: the map to the Čech hypercohomology from the
  cohomology of the total Čech complex of a `u`-small open cover `U`.
* `TauCeti.Topology.finiteCechHypercohomologyIso X A n`: on a compact space, the isomorphism
  between the colimit over finite indexed covers and the Čech hypercohomology.

## Main results

* `TauCeti.Topology.cechTotalComplexHomologyMap_comp_toCechHypercohomology`:
  `toCechHypercohomology` is natural with respect to refinements of open covers;
  `TauCeti.Topology.homologyMap_cechTotalComplexMap_comp_toCechHypercohomology_app` is its
  component at a presheaf of complexes.
* `TauCeti.Topology.toCechHypercohomology_comp_finiteCechHypercohomologyIso_inv`: the inverse of
  `finiteCechHypercohomologyIso` on the image of the total Čech cohomology of a small open cover.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25 (tag 01FP), for total Čech complexes, and
  §20.15 (tag 09UY) for the colimit over covers.
* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A:
  Definition A.4.3 and Lemma A.4.4, for the cofinality of finite covers of compact spaces.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe v' u u'

namespace TauCeti.Topology

variable {X : Type u} [TopologicalSpace X] (A : Type u') [Category.{v'} A] [Preadditive A]
  [HasZeroObject A] [HasProducts.{u} A] [HasCoproducts.{0} A] [CategoryWithHomology A]
  [HasColimitsOfShape (PointOpenCover X) A] (n : ℤ)

/-- The map from the cohomology of the total Čech complex of a `u`-small open cover `U` of `X` to
the Čech hypercohomology on `X`, natural in the presheaf of complexes: the map induced by a
refinement of `U` by a point-neighborhood cover, followed by the structure map of the colimit. It
depends on neither choice (`TauCeti.Topology.toCechHypercohomology_eq`). -/
def toCechHypercohomology {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) :
    TauCeti.CategoryTheory.cechTotalComplexFunctor U ⋙
        HomologicalComplex.homologyFunctor A _ n ⟶ cechHypercohomology X A n :=
  TauCeti.CategoryTheory.toCechHypercohomology A _ _ n (FormalCoproduct.mk ι U)
    (PointOpenCover.exists_refinement U hU)

/-- `toCechHypercohomology` is the map `TauCeti.CategoryTheory.toCechHypercohomology` to the
colimit over the point-neighborhood cover system. -/
theorem toCechHypercohomology_def {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U) :
    toCechHypercohomology A n U hU =
      TauCeti.CategoryTheory.toCechHypercohomology A PointOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) n (FormalCoproduct.mk ι U) (PointOpenCover.exists_refinement U hU) :=
  (rfl)

/-- For a point-neighborhood cover, `toCechHypercohomology` is the structure map of the
colimit. -/
@[simp]
theorem toCechHypercohomology_opens (V : PointOpenCover X) :
    toCechHypercohomology A n V.opens V.isOpenCover =
      TauCeti.CategoryTheory.cechHypercohomologyι PointOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) n V :=
  TauCeti.CategoryTheory.toCechHypercohomology_self A _ _ n V _

/-- Compute the structure map of any small cover using any point-neighborhood cover refining it,
independently of the refinement chosen in its definition. -/
theorem toCechHypercohomology_eq {ι : Type u} (U : ι → Opens X) (hU : IsOpenCover U)
    (V : PointOpenCover X) (φ : V.toFormalCoproduct ⟶ FormalCoproduct.mk ι U) :
    toCechHypercohomology A n U hU =
      TauCeti.CategoryTheory.cechTotalComplexHomologyMap A n φ ≫
        TauCeti.CategoryTheory.cechHypercohomologyι PointOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) n V :=
  TauCeti.CategoryTheory.toCechHypercohomology_eq A _ _ n _ V φ

/-- **`toCechHypercohomology` is natural with respect to refinements.** If the open cover `V`
refines the open cover `U` through `φ`, the map from the total Čech cohomology of `U` to the Čech
hypercohomology on `X` factors through the map induced by `φ`. -/
@[reassoc]
theorem cechTotalComplexHomologyMap_comp_toCechHypercohomology {ι κ : Type u} {U : ι → Opens X}
    {V : κ → Opens X} (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) (hU : IsOpenCover U)
    (hV : IsOpenCover V) :
    TauCeti.CategoryTheory.cechTotalComplexHomologyMap A n φ ≫ toCechHypercohomology A n V hV =
      toCechHypercohomology A n U hU :=
  TauCeti.CategoryTheory.cechTotalComplexHomologyMap_comp_toCechHypercohomology A _ _ n φ _

/-- The component at a presheaf of complexes `P` of
`cechTotalComplexHomologyMap_comp_toCechHypercohomology`: the map on the cohomology of total Čech
complexes of `P` induced by a refinement `φ` of the open cover `U` by the open cover `V`, followed
by the structure map of `V`, is the structure map of `U`. -/
@[reassoc]
theorem homologyMap_cechTotalComplexMap_comp_toCechHypercohomology_app {ι κ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U)
    (hU : IsOpenCover U) (hV : IsOpenCover V) (P : (Opens X)ᵒᵖ ⥤ CochainComplex A ℤ) :
    HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechTotalComplexMap P φ) n ≫
        (toCechHypercohomology A n V hV).app P =
      (toCechHypercohomology A n U hU).app P :=
  TauCeti.CategoryTheory.homologyMap_cechTotalComplexMap_comp_toCechHypercohomology_app A _ _ n
    φ _ P

variable (X) [CompactSpace X] [HasColimitsOfShape (FiniteOpenCover X) A]

/-- **Finite covers compute Čech hypercohomology on a compact space.** On a compact space, the
colimit of the cohomologies of total Čech complexes over the finite indexed covers is canonically
isomorphic to the Čech hypercohomology, naturally in the presheaf of complexes. No separation
axiom is assumed. -/
def finiteCechHypercohomologyIso :
    TauCeti.CategoryTheory.cechHypercohomology A (FiniteOpenCover.toFormalCoproduct (X := X))
        (fun _ _ h ↦ h) n ≅ cechHypercohomology X A n :=
  TauCeti.CategoryTheory.cechHypercohomologyIso A _ _ _ _ n
    (fun W ↦ PointOpenCover.exists_refinement W.opens W.isOpenCover)
    (fun V ↦ FiniteOpenCover.exists_refinement V.opens V.isOpenCover)

/-- The isomorphism `finiteCechHypercohomologyIso` sends the structure map at a finite cover to
the map `toCechHypercohomology` of that cover. -/
@[reassoc (attr := simp)]
theorem cechHypercohomologyι_comp_finiteCechHypercohomologyIso_hom (W : FiniteOpenCover X) :
    TauCeti.CategoryTheory.cechHypercohomologyι FiniteOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) n W ≫ (finiteCechHypercohomologyIso X A n).hom =
      toCechHypercohomology A n W.opens W.isOpenCover := by
  rw [finiteCechHypercohomologyIso, TauCeti.CategoryTheory.cechHypercohomologyIso_hom]
  exact TauCeti.CategoryTheory.cechHypercohomologyι_comp_cechHypercohomologyComparison A _ _ _ _ n
    _ W

/-- The inverse of `finiteCechHypercohomologyIso` sends the image of the total Čech cohomology of
any `u`-small open cover to the map induced by a refinement by a finite indexed cover, followed by
the structure map at that finite cover. -/
@[reassoc]
theorem toCechHypercohomology_comp_finiteCechHypercohomologyIso_inv {ι : Type u}
    (U : ι → Opens X) (hU : IsOpenCover U) (W : FiniteOpenCover X)
    (φ : W.toFormalCoproduct ⟶ FormalCoproduct.mk ι U) :
    toCechHypercohomology A n U hU ≫ (finiteCechHypercohomologyIso X A n).inv =
      TauCeti.CategoryTheory.cechTotalComplexHomologyMap A n φ ≫
        TauCeti.CategoryTheory.cechHypercohomologyι FiniteOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) n W := by
  rw [finiteCechHypercohomologyIso, TauCeti.CategoryTheory.cechHypercohomologyIso_inv]
  exact (TauCeti.CategoryTheory.toCechHypercohomology_comp_cechHypercohomologyComparison A _ _ _ _
    n _ _ _).trans (TauCeti.CategoryTheory.toCechHypercohomology_eq A _ _ n _ W φ)

end TauCeti.Topology
