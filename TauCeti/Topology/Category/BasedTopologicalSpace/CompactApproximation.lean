/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.Topology.Category.BasedTopologicalSpace.HomotopyGroup
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Homotopy groups commute with coherent approximations

Let `F : J ⥤ TopCat` be a diagram of spaces, `q` a point of a space `F j` of the diagram, and `c` a
cocone over `F`. The point `q` has an image `F.map f q` in `F k` for every morphism `f : j ⟶ k`, so
the spaces after `F j` form a diagram of based spaces indexed by `Under j`
(`TauCeti.BasedTopologicalSpace.underDiagram`), and the apex of `c`, based at the image of `q`, is a
cocone over it (`TauCeti.BasedTopologicalSpace.underCocone`).

If `J` is filtered and `c` approximates its apex coherently on compact sets
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox`), as the realization of a filtered colimit
of simplicial sets does, then the homotopy groups of the apex at the image of `q` are the colimits
of the homotopy groups of this based diagram
(`TauCeti.BasedTopologicalSpace.isColimitMapCoconeHomotopyGroupFunctor`). This assembles
`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_homotopyGroupMap_ι_app_eq` and
`TauCeti.exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq` into a universal property.

## Main declarations

* `TauCeti.BasedTopologicalSpace.underDiagram`, `TauCeti.BasedTopologicalSpace.underCocone`: the
  based diagram and the based cocone determined by a point of one of the spaces of a diagram.
* `TauCeti.BasedTopologicalSpace.isColimitMapCoconeHomotopyGroupFunctor`: the homotopy groups of
  a coherently approximated space are the colimits, in the category of groups, of those of the
  diagram.
* `TauCeti.BasedTopologicalSpace.isColimitMapCoconeHomotopyCommGroupFunctor`: the same in the
  category of commutative groups, when there are two distinct cube directions.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, proof of
  Proposition 4.13 (homotopy groups of an increasing union of subcomplexes).
-/

public section

noncomputable section

universe t u v w

open CategoryTheory Limits

namespace TauCeti.BasedTopologicalSpace

section Diagram

variable {J : Type*} [Category J] (F : J ⥤ TopCat.{w}) {j : J} (q : F.obj j)

/-- The diagram of based spaces determined by a point `q` of a space `F j` of a diagram: a morphism
`f : j ⟶ k` is sent to the space `F k`, based at the image `F.map f q` of `q`. -/
-- Exposed, like `underCocone`, so that the homotopy groups of its values can be read off as the
-- homotopy groups of the spaces of the diagram.
@[expose, simps]
def underDiagram : Under j ⥤ BasedTopologicalSpace.{w} where
  obj f := ⟨F.obj f.right, F.map f.hom q⟩
  map φ := ⟨(F.map φ.right).hom,
    (ConcreteCategory.congr_hom (F.map_comp _ _) q).symm.trans (by rw [Under.w φ])⟩
  map_id _ := Hom.ext (by simp)
  map_comp _ _ := Hom.ext (by simp)

variable {F}

/-- The apex of a cocone over a diagram of spaces, based at the image of a point `q` of a space
`F j` of the diagram, as a cocone over the based diagram determined by `q`. -/
@[expose, simps]
def underCocone (c : Cocone F) : Cocone (underDiagram F q) where
  pt := ⟨c.pt, c.ι.app j q⟩
  ι.app f := ⟨(c.ι.app f.right).hom, ConcreteCategory.congr_hom (c.w f.hom) q⟩
  ι.naturality _ _ φ := by
    have h := congrArg TopCat.Hom.hom (c.w φ.right)
    rw [TopCat.hom_comp] at h
    exact Hom.ext ((Hom.toContinuousMap_comp _ _).trans (h.trans (by simp)))

end Diagram

variable {J : Type u} [Category.{t} J] [IsFilteredOrEmpty J] {F : J ⥤ TopCat.{w}}
  {c : Cocone F} {j : J} (q : F.obj j) (N : Type v) [DecidableEq N] [Finite N]

/-- **Homotopy groups commute with coherent approximations.** Let `c` be a cocone over a filtered
diagram `F` of spaces which approximates its apex coherently on compact sets, and `q` a point of a
space `F j`. Then the homotopy group `π_N(c.pt, c.ι.app j q)` is the colimit of the groups
`π_N(F k, F.map f q)` over the morphisms `f : j ⟶ k`. -/
def isColimitMapCoconeHomotopyGroupFunctor [Nonempty N] (hc : c.IsCoherentCompactApprox) :
    IsColimit ((homotopyGroupFunctor N).mapCocone (underCocone q c)) := by
  -- The index category may be larger than the groups. After lifting them to a common universe,
  -- filtered colimits of groups exist and the forgetful functor to types reflects them.
  have : PreservesFilteredColimitsOfSize.{t, max u t} (forget GrpCat.{max u t v w}) :=
    preservesFilteredColimitsOfSize_shrink.{max u t, max u t v w, t, max u t v w} _
  have : HasColimitsOfShape (AsSmall.{max u t v w} (Under j)) GrpCat.{max u t v w} :=
    ⟨fun K ↦ ⟨⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit K⟩⟩⟩
  have : HasColimitsOfShape (Under j) GrpCat.{max u t v w} :=
    hasColimitsOfShape_of_equivalence AsSmall.equiv.symm
  have : ReflectsColimitsOfShape (Under j) (forget GrpCat.{max u t v w}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  -- By definition, `homotopyGroupFunctor N` acts on elements by `HomotopyGroup.map`
  -- (`homotopyGroupFunctor_map_hom_apply`), and `GrpCat.uliftFunctor` applies such a map under
  -- `ULift.up`, so both conditions are about these maps.
  refine isColimitOfReflects (GrpCat.uliftFunctor.{max u t, max v w} ⋙ forget _)
    (Types.FilteredColimit.isColimitOf' _ _ (fun ⟨x⟩ ↦ ?_) fun f ⟨a⟩ ⟨b⟩ hab ↦ ?_)
  · obtain ⟨k, f, y, hy⟩ := hc.exists_homotopyGroupMap_ι_app_eq q x
    exact ⟨Under.mk f, ⟨y⟩, congrArg ULift.up hy.symm⟩
  · obtain ⟨k, g, hk⟩ := exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq
      hc.exists_comp_ι_app_homotopic_map
        ((HomotopyGroup.map_eq_map_congr rfl _ rfl).1 (congrArg ULift.down hab))
    exact ⟨Under.mk (f.hom ≫ g), Under.homMk g,
      congrArg ULift.up ((HomotopyGroup.map_eq_map_congr rfl rfl _).1 hk)⟩

/-- **Homotopy groups commute with coherent approximations**, in the category of commutative groups.
This is `TauCeti.BasedTopologicalSpace.isColimitMapCoconeHomotopyGroupFunctor` for the homotopy
groups with two distinct cube directions, such as `π_n` for `n ≥ 2`. -/
def isColimitMapCoconeHomotopyCommGroupFunctor [Nontrivial N] (hc : c.IsCoherentCompactApprox) :
    IsColimit ((homotopyCommGroupFunctor N).mapCocone (underCocone q c)) :=
  -- Forgetting commutativity turns `homotopyCommGroupFunctor N` into `homotopyGroupFunctor N`, by
  -- definition of the two functors.
  isColimitOfReflects (forget₂ CommGrpCat GrpCat) (isColimitMapCoconeHomotopyGroupFunctor q N hc)

end TauCeti.BasedTopologicalSpace
