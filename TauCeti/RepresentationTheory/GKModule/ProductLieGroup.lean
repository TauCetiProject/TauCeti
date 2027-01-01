/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Pi
public import TauCeti.Geometry.Lie.Adjoint.Representation.Pi
public import TauCeti.RepresentationTheory.GKModule.PiTensorProduct.Basic

/-!
# The product of the pairs at infinity

For a finite product of real Lie groups with given subgroups, identify
the complexified Lie algebra and the product subgroup with the products of
the corresponding local objects. The adjoint actions agree. This supplies
the maps used to tensor the local modules at the infinite places.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

open Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners ℝ (E i) (H i))
  (G : ι → Type*) [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
  [∀ i, Group (G i)] [∀ i, LieGroup (I i) ∞ (G i)]

namespace GKModule.ProductHom

variable (K : ∀ i, Subgroup (G i))

/-- The morphism from the pair of the product to the product of the individual pairs.
Its two components identify the product subgroup and the complexified Lie algebra
with the corresponding products. -/
def ofLieGroups : ProductHom
    ((complexAd (ModelWithCorners.pi I) (∀ i, G i)).comp (Subgroup.pi Set.univ K).subtype)
    (fun i ↦ (complexAd (I i) (G i)).comp (K i).subtype) where
  compact := (Subgroup.piEquiv K).toMonoidHom
  lie := (baseChangeGroupLieAlgebraPiEquiv ℂ I G).toLieHom
  map_ad g X i := by simp

-- Parentheses suppress automatic defeq inference, so the body of ofLieGroups stays hidden.
@[simp]
theorem ofLieGroups_compact :
    (ofLieGroups I G K).compact = (Subgroup.piEquiv K).toMonoidHom :=
  (rfl)

@[simp]
theorem ofLieGroups_lie :
    (ofLieGroups I G K).lie = (baseChangeGroupLieAlgebraPiEquiv ℂ I G).toLieHom :=
  (rfl)

end GKModule.ProductHom

end TauCeti
