/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Surgery.Basic
public import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.Category.TopCat.ClosedEmbedding

/-!
# Constructing surgery on a framed sphere

The exterior and replacement piece are glued along the entire parametrized boundary, using the
pushout in `TopCat`. The framing and the exterior are those of `Topology.Surgery.Basic`; neither a
resulting space nor embeddings into a resulting space are supplied as input.

## Main definitions and results

* `TauCeti.SphereSurgery.pushoutSpace`: the topological pushout along an injective framing with
  continuous exterior boundary inclusion, without assuming that this inclusion is closed.
* `TauCeti.SphereSurgery.ofPushout`: the pushout carries a `SphereSurgery` when the original
  exterior boundary inclusion is a closed embedding.
* `TauCeti.SphereSurgery.isClosedEmbedding_boundaryInclusion`: every `SphereSurgery` forces that
  same original boundary inclusion to be a closed embedding.

These are constructions of topological carriers. They do not assert that the carrier is a
manifold, construct a surgery trace, or identify smooth or PL structures.
-/

public section

noncomputable section

open Set Topology Metric CategoryTheory Limits

universe u

namespace TauCeti

variable {E F M : Type u} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

private theorem isClosedEmbedding_ballSphereBoundary :
    IsClosedEmbedding (ballSphereBoundaryInclusion (E := E) (F := F)) := by
  have hi : IsClosedEmbedding
      (inclusion (sphere_subset_closedBall :
        sphere (0 : E) 1 ⊆ closedBall (0 : E) 1)) :=
    .inclusion _ (isClosed_sphere.preimage continuous_subtypeVal)
  have hmap : ballSphereBoundaryInclusion (E := E) (F := F) =
      Prod.map (inclusion sphere_subset_closedBall) id := by
    funext q
    apply Prod.ext
    · apply Subtype.ext
      exact coe_ballSphereBoundaryInclusion_fst q
    · exact ballSphereBoundaryInclusion_snd q
  rw [hmap]
  exact hi.prodMap (IsClosedEmbedding.id (X := sphere (0 : F) 1))

namespace SphereSurgery

variable [TopologicalSpace M]
  {φ : sphere (0 : E) 1 × closedBall (0 : F) 1 → M}

/-- Glue the actual exterior of the framing to the replacement piece along its full boundary. -/
def pushoutSpace (hφ : Function.Injective φ)
    (hboundary : Continuous (sphereExteriorBoundaryInclusion hφ)) : TopCat.{u} :=
  pushout
    (TopCat.ofHom ⟨sphereExteriorBoundaryInclusion hφ, hboundary⟩)
    (TopCat.ofHom ⟨ballSphereBoundaryInclusion, continuous_ballSphereBoundaryInclusion⟩)

/-- The closed-piece axioms of any surgery force its original exterior boundary inclusion to be
a closed embedding. In particular, this is a necessary condition for `ofPushout`. -/
theorem isClosedEmbedding_boundaryInclusion
    {hφ : Function.Injective φ}
    {Y : Type u} [TopologicalSpace Y] (S : SphereSurgery hφ Y) :
    IsClosedEmbedding (sphereExteriorBoundaryInclusion hφ) := by
  refine IsClosedEmbedding.of_comp S.isClosedEmbedding_exteriorEmbedding.isEmbedding ?_
  have h : S.exteriorEmbedding ∘ sphereExteriorBoundaryInclusion hφ =
      S.ballSphereEmbedding ∘ ballSphereBoundaryInclusion :=
    funext S.exteriorEmbedding_sphereExteriorBoundaryInclusion
  rw [h]
  exact S.isClosedEmbedding_ballSphereEmbedding.comp isClosedEmbedding_ballSphereBoundary

/-- The actual topological pushout is a surgery when its original exterior seam is a closed
embedding. All embeddings and overlap axioms in the result are derived from the pushout. -/
def ofPushout (hφ : Function.Injective φ)
    (hseam : IsClosedEmbedding (sphereExteriorBoundaryInclusion hφ)) :
    SphereSurgery hφ (pushoutSpace hφ hseam.continuous) := by
  let f := TopCat.ofHom ⟨sphereExteriorBoundaryInclusion hφ, hseam.continuous⟩
  let g := TopCat.ofHom
    ⟨ballSphereBoundaryInclusion (E := E) (F := F), continuous_ballSphereBoundaryInclusion⟩
  have sq := IsPushout.of_hasPushout f g
  refine
    { exteriorEmbedding := pushout.inl f g
      isClosedEmbedding_exteriorEmbedding :=
        TauCeti.TopCat.isClosedEmbedding_of_isPushout sq isClosedEmbedding_ballSphereBoundary
      ballSphereEmbedding := pushout.inr f g
      isClosedEmbedding_ballSphereEmbedding :=
        TauCeti.TopCat.isClosedEmbedding_of_isPushout sq.flip hseam
      exteriorEmbedding_sphereExteriorBoundaryInclusion := sq.w_apply
      range_union_range := TauCeti.TopCat.range_union_range_of_isPushout sq
      range_inter_range_subset := ?_ }
  rintro p ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  obtain ⟨q, _, hqy⟩ :=
    (TauCeti.TopCat.inl_eq_inr_iff_of_isPushout sq hseam.injective x y).1 (hx.trans hy.symm)
  exact ⟨q, (congrArg (pushout.inr f g) hqy).trans hy⟩

end SphereSurgery

end TauCeti
