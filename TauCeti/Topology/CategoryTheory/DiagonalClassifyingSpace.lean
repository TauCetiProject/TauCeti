/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.Diagonal
public import TauCeti.Topology.CategoryTheory.ThinClassifyingSpace
import TauCeti.Topology.CategoryTheory.Latching

/-!
# The diagonal singular model of the classifying space of a topological category

Let `C` be a small category with a topology on its total space of arrows. Its thin classifying
space `TauCeti.thinClassifyingSpace C` is the realization of its topological nerve `N C`. The
**diagonal classifying space** `TauCeti.diagonalClassifyingSpace C` is the realization of the
simplicial set whose `n`-simplices are the singular simplices `Δⁿ → N_n C`. It is a CW complex, and
it is mapped to the thin classifying space by `[σ, w] ↦ [σ w, w]`
(`TauCeti.diagonalToThinClassifyingSpace`).

If `C` is étale, that is, its source map is a local homeomorphism, and if its units are continuous
and its space of arrows is Hausdorff, then the degenerate simplices of the nerve form a clopen set
in every degree. So the nerve is a proper simplicial space, and the comparison is a weak homotopy
equivalence (`TauCeti.isWeakHomotopyEquivalence_diagonalToThinClassifyingSpace`). In particular this
holds for the proper étale groupoids which present orbifolds. For them the diagonal classifying
space is the model of the classifying space on which homotopy classes of maps and cellular
constructions are available without assuming that the thin classifying space has CW type.

For a groupoid, the projection of the diagonal classifying space to the orbit space
(`TauCeti.diagonalClassifyingSpace.coarseMap`) is the composite of the comparison with the
projection of the thin classifying space.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, in: Orbifolds in Mathematics and Physics,
  Contemp. Math. **310** (2002), 205–222, Section 4.
* G. Segal, *Categories and cohomology theories*, Topology **13** (1974), 293–312, Appendix A.
-/

public noncomputable section

open CategoryTheory Opposite Simplicial Topology Convexity SimplicialObject

universe v u

namespace TauCeti

section

variable (C : Type u) [Category.{v} C] [TopologicalSpace (Quiver.Total C)]

/-- The diagonal classifying space of a category whose total arrows carry a topology: the
realization of the diagonal singular complex of its topological nerve. -/
@[expose]
def diagonalClassifyingSpace : TopCat.{max u v} := |singularDiagonal.obj (topologicalNerve C)|

/-- The comparison `[σ, w] ↦ [σ w, w]` from the diagonal to the thin classifying space. -/
def diagonalToThinClassifyingSpace : diagonalClassifyingSpace C ⟶ thinClassifyingSpace C :=
  singularDiagonalToGeometricRealization (topologicalNerve C)

theorem diagonalToThinClassifyingSpace_eq :
    diagonalToThinClassifyingSpace C =
      singularDiagonalToGeometricRealization (topologicalNerve C) :=
  (rfl)

@[simp↓]
theorem diagonalToThinClassifyingSpace_toTopObjMk {n : ℕ}
    (σ : (singularDiagonal.obj (topologicalNerve C)) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    diagonalToThinClassifyingSpace C (SSet.toTopObjMk σ w) =
      geometricRealization.ι (topologicalNerve C) n
        (singularDiagonal.objEquiv (topologicalNerve C) (op ⦋n⦌) σ w, ULift.up w) :=
  singularDiagonalToGeometricRealization_toTopObjMk (topologicalNerve C) σ w

variable {C} {D : Type u} [Category.{v} D] [TopologicalSpace (Quiver.Total D)]

/-- The morphism of diagonal classifying spaces induced by a functor continuous on total arrows. -/
def diagonalClassifyingSpaceMap (Φ : C ⥤ D) (hΦ : Continuous Φ.toPrefunctor.mapTotal) :
    diagonalClassifyingSpace C ⟶ diagonalClassifyingSpace D :=
  SSet.toTop.map (singularDiagonal.map (topologicalNerveMap Φ hΦ))

theorem diagonalClassifyingSpaceMap_eq (Φ : C ⥤ D) (hΦ : Continuous Φ.toPrefunctor.mapTotal) :
    diagonalClassifyingSpaceMap Φ hΦ =
      SSet.toTop.map (singularDiagonal.map (topologicalNerveMap Φ hΦ)) := (rfl)

variable (C) in
@[simp] theorem diagonalClassifyingSpaceMap_id :
    diagonalClassifyingSpaceMap (𝟭 C) (Prefunctor.mapTotal_id (Q := C) ▸ continuous_id) =
      𝟙 (diagonalClassifyingSpace C) :=
  (congrArg (fun φ ↦ SSet.toTop.map (singularDiagonal.map φ)) (topologicalNerveMap_id C)).trans
    ((singularDiagonal ⋙ SSet.toTop).map_id _)

theorem diagonalClassifyingSpaceMap_comp {E : Type u} [Category.{v} E]
    [TopologicalSpace (Quiver.Total E)] (Φ : C ⥤ D) (Ψ : D ⥤ E)
    (hΦ : Continuous Φ.toPrefunctor.mapTotal) (hΨ : Continuous Ψ.toPrefunctor.mapTotal) :
    diagonalClassifyingSpaceMap (Φ ⋙ Ψ)
        (Prefunctor.mapTotal_comp Φ.toPrefunctor Ψ.toPrefunctor ▸ hΨ.comp hΦ) =
      diagonalClassifyingSpaceMap Φ hΦ ≫ diagonalClassifyingSpaceMap Ψ hΨ :=
  (congrArg (fun φ ↦ SSet.toTop.map (singularDiagonal.map φ))
    (topologicalNerveMap_comp Φ Ψ hΦ hΨ)).trans ((singularDiagonal ⋙ SSet.toTop).map_comp _ _)

/-- The comparison of the diagonal and the thin classifying spaces is natural in functors which are
continuous on total arrows. -/
@[reassoc]
theorem diagonalClassifyingSpaceMap_comp_diagonalToThinClassifyingSpace (Φ : C ⥤ D)
    (hΦ : Continuous Φ.toPrefunctor.mapTotal) :
    diagonalClassifyingSpaceMap Φ hΦ ≫ diagonalToThinClassifyingSpace D =
      diagonalToThinClassifyingSpace C ≫ thinClassifyingSpaceMap Φ hΦ := by
  rw [thinClassifyingSpaceMap_eq]
  exact singularDiagonalToGeometricRealization_naturality (topologicalNerveMap Φ hΦ)

section Etale

variable [TopologicalSpace C] [T2Space (Quiver.Total C)]
  (hu : Continuous fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C))
  (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))

include hu hs

/-- **The diagonal model of the classifying space of an étale category.** In a topological category
with continuous units, locally homeomorphic source and Hausdorff arrow space, the comparison of the
diagonal with the thin classifying space is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_diagonalToThinClassifyingSpace :
    (diagonalToThinClassifyingSpace C).hom.IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_singularDiagonalToGeometricRealization (topologicalNerve C)
    (isClosedEmbedding_σ _) (hasHomotopyExtensionProperty_nerve_degenerate hu hs)

/-- In a topological category with continuous units, locally homeomorphic source and Hausdorff arrow
space, the map from the diagonal classifying space to the realization of the singular simplicial
set of the thin classifying space is a homotopy equivalence. -/
theorem exists_homotopyEquiv_toTop_map_singularDiagonalToSing_topologicalNerve :
    ∃ e : ContinuousMap.HomotopyEquiv (diagonalClassifyingSpace C)
        |TopCat.toSSet.obj (thinClassifyingSpace C)|,
      e.toFun = (SSet.toTop.map (singularDiagonalToSing (topologicalNerve C))).hom :=
  exists_homotopyEquiv_toTop_map_singularDiagonalToSing (topologicalNerve C)
    (isClosedEmbedding_σ _) (hasHomotopyExtensionProperty_nerve_degenerate hu hs)

end Etale

end

namespace diagonalClassifyingSpace

variable {C : Type u} [Category.{u} C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))

/-- The coarse projection of the diagonal classifying space of a groupoid to its orbit space. It is
induced by the projections of the spaces of composable arrows. -/
def coarseMap : diagonalClassifyingSpace C ⟶ TopCat.of (Quotient (isIsomorphicSetoid C)) :=
  SSet.toTop.map (singularDiagonalAugment (topologicalNerve.coarseAugmentation hs)) ≫
    sSetTopAdj.counit.app _

/-- The coarse projection of the diagonal classifying space is the composite of the comparison with
the coarse projection of the thin classifying space. -/
@[reassoc (attr := simp)]
theorem diagonalToThinClassifyingSpace_comp_coarseMap :
    diagonalToThinClassifyingSpace C ≫ thinClassifyingSpace.coarseMap hs = coarseMap hs := by
  rw [diagonalToThinClassifyingSpace_eq, thinClassifyingSpace.coarseMap_eq_augment]
  exact singularDiagonalToGeometricRealization_comp_augment (topologicalNerve.coarseAugmentation hs)

/-- The coarse projection sends the point of `σ : Δⁿ → N_n C` with coordinates `w` to the class of
the first object of the string `σ w` of composable arrows. -/
@[simp↓]
theorem coarseMap_toTopObjMk {n : ℕ} (σ : (singularDiagonal.obj (topologicalNerve C)) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    coarseMap hs (SSet.toTopObjMk σ w) = Quotient.mk (isIsomorphicSetoid C)
      ((singularDiagonal.objEquiv (topologicalNerve C) (op ⦋n⦌) σ w).obj 0) := by
  rw [← diagonalToThinClassifyingSpace_comp_coarseMap]
  exact (congrArg (thinClassifyingSpace.coarseMap hs)
    (diagonalToThinClassifyingSpace_toTopObjMk C σ w)).trans
      (thinClassifyingSpace.coarseMap_ι hs n _ _)

end diagonalClassifyingSpace

end TauCeti
