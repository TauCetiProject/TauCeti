/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Surgery.Basic

/-!
# Changing the exterior of a framed-sphere surgery

An exterior homeomorphism that preserves every parametrized boundary point transports a surgery
record while retaining its result and replacement piece. An ambient homeomorphism supplies such
an exterior map by pulling points back through its inverse. This differs from transporting the
surgery result, which postcomposes both embeddings. The framing is a raw injective map: no
continuity, PL structure, ambient isotopy or trace is asserted by this construction.
-/

public section

noncomputable section

open Set Metric

namespace TauCeti.SphereSurgery

variable {E F M M' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [TopologicalSpace M] [TopologicalSpace M']
  {φ : sphere (0 : E) 1 × closedBall (0 : F) 1 → M}
  {hφ : Function.Injective φ} {Y : Type*} [TopologicalSpace Y]

/-- Change the exterior along a homeomorphism preserving the whole parametrized seam. -/
def transExterior (S : SphereSurgery hφ Y)
    {φ' : sphere (0 : E) 1 × closedBall (0 : F) 1 → M'}
    (hφ' : Function.Injective φ') (H : sphereExterior φ' ≃ₜ sphereExterior φ)
    (hH : ∀ q, H (sphereExteriorBoundaryInclusion hφ' q) =
      sphereExteriorBoundaryInclusion hφ q) : SphereSurgery hφ' Y := by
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
    rw [Function.comp_apply, hH, S.exteriorEmbedding_sphereExteriorBoundaryInclusion]
  · rw [range_comp, H.range_coe, image_univ, S.range_union_range]
  · rintro y ⟨⟨x, hx⟩, ⟨p, hp⟩⟩
    exact S.range_inter_range_subset ⟨⟨H x, hx⟩, ⟨p, hp⟩⟩

/-- Every exterior point is evaluated through the specified exterior homeomorphism. -/
@[simp]
theorem transExterior_exteriorEmbedding (S : SphereSurgery hφ Y)
    {φ' : sphere (0 : E) 1 × closedBall (0 : F) 1 → M'}
    (hφ' : Function.Injective φ') (H : sphereExterior φ' ≃ₜ sphereExterior φ)
    (hH : ∀ q, H (sphereExteriorBoundaryInclusion hφ' q) =
      sphereExteriorBoundaryInclusion hφ q) (x : sphereExterior φ') :
    (S.transExterior hφ' H hH).exteriorEmbedding x = S.exteriorEmbedding (H x) := (rfl)

/-- Exterior transport retains the entire replacement piece. -/
@[simp]
theorem transExterior_ballSphereEmbedding (S : SphereSurgery hφ Y)
    {φ' : sphere (0 : E) 1 × closedBall (0 : F) 1 → M'}
    (hφ' : Function.Injective φ') (H : sphereExterior φ' ≃ₜ sphereExterior φ)
    (hH : ∀ q, H (sphereExteriorBoundaryInclusion hφ' q) =
      sphereExteriorBoundaryInclusion hφ q) (p : closedBall (0 : E) 1 × sphere (0 : F) 1) :
    (S.transExterior hφ' H hH).ballSphereEmbedding p = S.ballSphereEmbedding p := (rfl)

/-- Identity exterior transport restores the whole surgery record. -/
@[simp]
theorem transExterior_refl (S : SphereSurgery hφ Y) :
    S.transExterior hφ (Homeomorph.refl (sphereExterior φ)) (fun _ => rfl) = S := by
  ext <;> rfl

/-- Successive exterior transports compose on the whole surgery record. -/
@[simp]
theorem transExterior_trans (S : SphereSurgery hφ Y)
    {φ' : sphere (0 : E) 1 × closedBall (0 : F) 1 → M'}
    (hφ' : Function.Injective φ') (H : sphereExterior φ' ≃ₜ sphereExterior φ)
    (hH : ∀ q, H (sphereExteriorBoundaryInclusion hφ' q) =
      sphereExteriorBoundaryInclusion hφ q)
    {M'' : Type*} [TopologicalSpace M'']
    {φ'' : sphere (0 : E) 1 × closedBall (0 : F) 1 → M''}
    (hφ'' : Function.Injective φ'') (H' : sphereExterior φ'' ≃ₜ sphereExterior φ')
    (hH' : ∀ q, H' (sphereExteriorBoundaryInclusion hφ'' q) =
      sphereExteriorBoundaryInclusion hφ' q) :
    (S.transExterior hφ' H hH).transExterior hφ'' H' hH' =
      S.transExterior hφ'' (H'.trans H) (fun q => (congrArg H (hH' q)).trans (hH q)) := by
  ext <;> rfl

/-- Change the framing's ambient source, retaining the surgery result and replacement piece. -/
def transAmbientHomeomorph (S : SphereSurgery hφ Y) (e : M ≃ₜ M') :
    SphereSurgery (e.injective.comp hφ) Y := by
  let H : sphereExterior (e ∘ φ) ≃ₜ sphereExterior φ :=
    e.symm.sets (e.toEquiv.sphereExterior_comp (φ := φ))
  refine S.transExterior (e.injective.comp hφ) H ?_
  intro q
  apply Subtype.ext
  -- The restricted homeomorphism has underlying function `e.symm`; the public boundary
  -- coercion lemmas then expose the two framing values without unfolding Basic's definitions.
  change e.symm (sphereExteriorBoundaryInclusion (e.injective.comp hφ) q : M') =
    (sphereExteriorBoundaryInclusion hφ q : M)
  rw [coe_sphereExteriorBoundaryInclusion_apply,
    coe_sphereExteriorBoundaryInclusion_apply, Function.comp_apply]
  exact e.symm_apply_apply _

/-- Every new exterior point is sent to its inverse ambient point in the original exterior. -/
@[simp]
theorem transAmbientHomeomorph_exteriorEmbedding (S : SphereSurgery hφ Y) (e : M ≃ₜ M')
    (x : sphereExterior (e ∘ φ)) :
    (S.transAmbientHomeomorph e).exteriorEmbedding x =
      S.exteriorEmbedding ⟨e.symm x, by
        have hx : (x : M') ∈ sphereExterior (e ∘ φ) := x.property
        change (x : M') ∈ sphereExterior (e.toEquiv ∘ φ) at hx
        rw [e.toEquiv.sphereExterior_comp (φ := φ)] at hx
        exact hx⟩ := by
  apply congrArg S.exteriorEmbedding
  apply Subtype.ext
  rfl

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

/-- Successive ambient transports equal transport through the composite on the whole record. -/
@[simp]
theorem transAmbientHomeomorph_trans (S : SphereSurgery hφ Y)
    {M'' : Type*} [TopologicalSpace M''] (e : M ≃ₜ M') (f : M' ≃ₜ M'') :
    (S.transAmbientHomeomorph e).transAmbientHomeomorph f =
      S.transAmbientHomeomorph (e.trans f) := by
  ext <;> rfl

end TauCeti.SphereSurgery
