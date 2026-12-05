/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Surgery.Basic

/-!
# Changing the ambient source of a framed-sphere surgery

An ambient homeomorphism sends the entire framing into the new ambient space. The surgery
result and its whole replacement piece remain unchanged; every new exterior point is pulled
back through the inverse ambient homeomorphism. This differs from transporting the surgery
result, which postcomposes both embeddings. The framing is a raw injective map: no continuity,
PL structure, ambient isotopy or trace is asserted by this construction.
-/

public section

noncomputable section

open Set Metric

namespace TauCeti.SphereSurgery

variable {E F M M' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [TopologicalSpace M] [TopologicalSpace M']
  {φ : sphere (0 : E) 1 × closedBall (0 : F) 1 → M}
  {hφ : Function.Injective φ} {Y : Type*} [TopologicalSpace Y]

/-- Change the framing's ambient source, retaining the surgery result and replacement piece. -/
def transAmbientHomeomorph (S : SphereSurgery hφ Y) (e : M ≃ₜ M') :
    SphereSurgery (e.injective.comp hφ) Y := by
  have hset : sphereExterior (e ∘ φ) = e '' sphereExterior φ := by
    rw [show sphereExterior (e ∘ φ) = ((e ∘ φ) '' {p | ‖(p.2 : F)‖ < 1})ᶜ from
          Set.ext fun _ => mem_sphereExterior,
        show sphereExterior φ = (φ '' {p | ‖(p.2 : F)‖ < 1})ᶜ from
          Set.ext fun _ => mem_sphereExterior,
        Set.image_comp, e.image_compl]
  let H : sphereExterior (e ∘ φ) ≃ₜ sphereExterior φ := e.symm.sets (by
    rw [e.preimage_symm]
    exact hset)
  refine
    { exteriorEmbedding := S.exteriorEmbedding ∘ H
      isClosedEmbedding_exteriorEmbedding :=
        S.isClosedEmbedding_exteriorEmbedding.comp H.isClosedEmbedding
      ballSphereEmbedding := S.ballSphereEmbedding
      isClosedEmbedding_ballSphereEmbedding := S.isClosedEmbedding_ballSphereEmbedding
      exteriorEmbedding_sphereExteriorBoundaryInclusion := ?_
      range_union_range := ?_
      range_inter_range_subset := ?_ }
  · intro q
    have hx : H (sphereExteriorBoundaryInclusion (e.injective.comp hφ) q) =
        sphereExteriorBoundaryInclusion hφ q := by
      apply Subtype.ext
      change e.symm (sphereExteriorBoundaryInclusion (e.injective.comp hφ) q : M') =
        (sphereExteriorBoundaryInclusion hφ q : M)
      rw [coe_sphereExteriorBoundaryInclusion_apply,
        coe_sphereExteriorBoundaryInclusion_apply, Function.comp_apply]
      exact e.symm_apply_apply _
    rw [Function.comp_apply, hx, S.exteriorEmbedding_sphereExteriorBoundaryInclusion]
  · rw [range_comp, H.range_coe, image_univ, S.range_union_range]
  · rintro y ⟨⟨x, hx⟩, ⟨p, hp⟩⟩
    exact S.range_inter_range_subset ⟨⟨H x, hx⟩, ⟨p, hp⟩⟩

/-- Every new exterior point uses its exact inverse ambient coordinate. The set restriction's
underlying function is definitionally the ambient inverse. -/
@[simp]
theorem transAmbientHomeomorph_exteriorEmbedding (S : SphereSurgery hφ Y) (e : M ≃ₜ M')
    (x : sphereExterior (e ∘ φ)) :
    (S.transAmbientHomeomorph e).exteriorEmbedding x =
      S.exteriorEmbedding ((e.symm.sets (s := sphereExterior (e ∘ φ))
        (t := sphereExterior φ) (by
          rw [e.preimage_symm]
          rw [show sphereExterior (e ∘ φ) = ((e ∘ φ) '' {p | ‖(p.2 : F)‖ < 1})ᶜ from
                Set.ext fun _ => mem_sphereExterior,
              show sphereExterior φ = (φ '' {p | ‖(p.2 : F)‖ < 1})ᶜ from
                Set.ext fun _ => mem_sphereExterior,
              Set.image_comp, e.image_compl])) x) := (rfl)

/-- Every replacement point retains its original image, including its entire boundary. -/
@[simp]
theorem transAmbientHomeomorph_ballSphereEmbedding (S : SphereSurgery hφ Y) (e : M ≃ₜ M')
    (p : closedBall (0 : E) 1 × sphere (0 : F) 1) :
    (S.transAmbientHomeomorph e).ballSphereEmbedding p = S.ballSphereEmbedding p := (rfl)

/-- Identity ambient transport restores the whole original surgery record. -/
@[simp]
theorem transAmbientHomeomorph_refl (S : SphereSurgery hφ Y) :
    S.transAmbientHomeomorph (Homeomorph.refl M) = S := by
  ext <;> rfl

/-- Successive ambient transports equal transport through the composite on the whole record.
Both framing functions and inverse ambient coordinates are definitionally the same. -/
@[simp]
theorem transAmbientHomeomorph_trans (S : SphereSurgery hφ Y)
    {M'' : Type*} [TopologicalSpace M''] (e : M ≃ₜ M') (f : M' ≃ₜ M'') :
    (S.transAmbientHomeomorph e).transAmbientHomeomorph f =
      S.transAmbientHomeomorph (e.trans f) := by
  ext <;> rfl

end TauCeti.SphereSurgery
