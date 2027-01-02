/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice
public import TauCeti.Topology.CategoryTheory.Nerve.EssentialEquivalence
import TauCeti.Topology.CategoryTheory.Groupoid.Constructions

/-!
# Slice presentations compute the classifying space of an action groupoid

Let a topological group `G` act continuously on a paracompact normal space `M`, and let `σ : X → M`
be a map such that the slice map `(h, y) ↦ h • σ y` is a local homeomorphism `G × X → M` and every
orbit meets the image of `σ`, such as the inclusion of a family of slices of a locally free action.
The pullback of the action groupoid `G ⋉ M` along `σ` is an étale groupoid presenting the orbit
space (see `TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice`). Its fat classifying space is
homotopy equivalent to that of `G ⋉ M` by the map induced by the inclusion functor
(`TauCeti.ActionGroupoid.fatClassifyingSpaceSliceHomotopyEquiv`). So the classifying space of the
orbifold presented by the slices does not depend on the slices, and it is that of the action.

## References

* G. Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS **34** (1968), 105–112.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Sections 2 and 4.
-/

public noncomputable section

open CategoryTheory Topology

open scoped ContinuousMap

universe u

namespace TauCeti.ActionGroupoid

variable {G M X : Type u} [Group G] [MulAction G M] [TopologicalSpace G] [TopologicalSpace M]
  [TopologicalSpace X] [IsTopologicalGroup G] [ContinuousSMul G M] [NormalSpace M]
  [ParacompactSpace M] {σ : X → M}

private instance : NormalSpace (ActionCategory G M) :=
  (objectHomeomorph G M).symm.normalSpace

private instance : ParacompactSpace (ActionCategory G M) :=
  (objectHomeomorph G M).isClosedEmbedding.paracompactSpace

/-- **The classifying space of a slice presentation.** If the slice map `(h, y) ↦ h • σ y` is a
local homeomorphism `G × X → M` and every orbit meets the image of `σ`, the fat classifying space of
the pullback of `G ⋉ M` along `σ` is homotopy equivalent to that of `G ⋉ M`. -/
def fatClassifyingSpaceSliceHomotopyEquiv
    (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    fatClassifyingSpace (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ≃ₕ
        fatClassifyingSpace (ActionCategory G M) :=
  have hσ := continuous_objEquiv_comp G M
    (TauCeti.MulAction.continuous_of_continuous_smul_slice hΦ.continuous)
  have := InducedCategory.isTopologicalGroupoid hσ
  fatClassifyingSpaceHomotopyEquiv (inducedFunctor _)
    (InducedCategory.isTopologicallyFull_inducedFunctor _ hσ)
    (InducedCategory.hasContinuousLocalLifts_inducedFunctor_of_isLocalHomeomorph_smul hΦ hsurj)

/-- The homotopy equivalence of a slice presentation is the map induced by the inclusion functor. -/
@[simp]
theorem coe_fatClassifyingSpaceSliceHomotopyEquiv
    (hΦ : IsLocalHomeomorph fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    ⇑(fatClassifyingSpaceSliceHomotopyEquiv hΦ hsurj) =
      fatClassifyingSpaceMap (inducedFunctor _)
        (InducedCategory.continuous_mapTotal_inducedFunctor _) :=
  have := InducedCategory.isTopologicalGroupoid (continuous_objEquiv_comp G M
    (TauCeti.MulAction.continuous_of_continuous_smul_slice hΦ.continuous))
  coe_fatClassifyingSpaceHomotopyEquiv ..

end TauCeti.ActionGroupoid
