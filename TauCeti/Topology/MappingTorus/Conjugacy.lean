/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingTorus.Basic

/-!
# Mapping tori of semiconjugate and conjugate homeomorphisms

`SurfaceBundlesAndFiberBundles` §5.3 asks that mapping tori of isotopic homeomorphisms are
homeomorphic over the circle and that bundles over the circle are classified, up to isomorphism
over the circle, by the conjugacy class of the monodromy. The map of mapping tori
`MappingTorus.map` induced by a continuous map intertwining two monodromies is already
constructed in `TauCeti.Topology.MappingTorus.Basic`; this file shows when it is a homeomorphism
and specializes to conjugate monodromies.

For homeomorphisms `h : F ≃ₜ G`, `φ : F ≃ₜ F` and `ψ : G ≃ₜ G` with
`Function.Semiconj h φ ψ` (that is, `h (φ x) = ψ (h x)`), the induced map of mapping tori is a
homeomorphism `mapHomeomorph h hs : MappingTorus φ ≃ₜ MappingTorus ψ`, with inverse induced by
`h.symm`. It lies over the circle, and on cylinder representatives it sends `[x, t]` to
`[h x, t]`. In particular, for a self-homeomorphism `h : F ≃ₜ F`, the mapping tori of `φ` and of
its conjugate `h * φ * h⁻¹` are homeomorphic over the circle (`conjHomeomorph`).

## Main results

* `TauCeti.MappingTorus.mapHomeomorph`: a semiconjugacy by a homeomorphism induces a homeomorphism
  of mapping tori.
* `TauCeti.MappingTorus.mapHomeomorph_mk` and `proj_mapHomeomorph`: its formula on cylinder
  representatives and its compatibility with the projections to the circle.
* `TauCeti.MappingTorus.conjHomeomorph`, `conjHomeomorph_mk` and `proj_conjHomeomorph`: the
  conjugacy special case `ψ = h * φ * h⁻¹`, homeomorphic over the circle.

The converse (that a homeomorphism of mapping tori over the circle is induced by a conjugacy of
monodromies) and the classification of all bundles over the circle are not proved here.
-/

public section

noncomputable section

open Topology

namespace TauCeti

namespace MappingTorus

variable {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]

/-- If `h` semiconjugates `φ` to `ψ`, then `h.symm` semiconjugates `ψ` back to `φ`. -/
private theorem semiconj_symm {h : F ≃ₜ G} {φ : F ≃ₜ F} {ψ : G ≃ₜ G}
    (hs : Function.Semiconj h φ ψ) : Function.Semiconj h.symm ψ φ := by
  intro y
  have h1 := hs (h.symm y)
  rw [h.apply_symm_apply] at h1
  rw [← h1, h.symm_apply_apply]

/-- A semiconjugacy of homeomorphisms read through their underlying continuous maps. -/
private theorem semiconj_toContinuousMap {h : F ≃ₜ G} {φ : F ≃ₜ F} {ψ : G ≃ₜ G}
    (hs : Function.Semiconj h φ ψ) : Function.Semiconj h.toContinuousMap φ ψ :=
  fun x => hs x

/-- **A semiconjugacy by a homeomorphism induces a homeomorphism of mapping tori.** If
`h : F ≃ₜ G` carries the monodromy `φ` to `ψ`, then `[x, t] ↦ [h x, t]` is a homeomorphism
`MappingTorus φ ≃ₜ MappingTorus ψ`; its inverse is induced by `h.symm`. -/
def mapHomeomorph {φ : F ≃ₜ F} {ψ : G ≃ₜ G} (h : F ≃ₜ G)
    (hs : Function.Semiconj h φ ψ) : MappingTorus φ ≃ₜ MappingTorus ψ where
  toFun := map φ ψ h.toContinuousMap (semiconj_toContinuousMap hs)
  invFun := map ψ φ h.symm.toContinuousMap
    (semiconj_toContinuousMap (semiconj_symm hs))
  left_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
    dsimp only
    rw [map_mk, map_mk]
    simp only [Homeomorph.coe_toContinuousMap, h.symm_apply_apply]
  right_inv z := by
    obtain ⟨⟨y, t⟩, rfl⟩ := mk_surjective ψ z
    dsimp only
    rw [map_mk, map_mk]
    simp only [Homeomorph.coe_toContinuousMap, h.apply_symm_apply]
  continuous_toFun := (map φ ψ h.toContinuousMap (semiconj_toContinuousMap hs)).continuous
  continuous_invFun :=
    (map ψ φ h.symm.toContinuousMap (semiconj_toContinuousMap (semiconj_symm hs))).continuous

/-- The homeomorphism induced by a semiconjugacy acts on cylinder representatives by
`[x, t] ↦ [h x, t]`. -/
@[simp]
theorem mapHomeomorph_mk {φ : F ≃ₜ F} {ψ : G ≃ₜ G} (h : F ≃ₜ G)
    (hs : Function.Semiconj h φ ψ) (x : F) (t : ℝ) :
    mapHomeomorph h hs (mk φ x t) = mk ψ (h x) t := by
  change map φ ψ h.toContinuousMap (semiconj_toContinuousMap hs) (mk φ x t) =
    mk ψ (h x) t
  rw [map_mk]
  rfl

/-- A homeomorphism of mapping tori induced by a semiconjugacy lies over the circle. -/
@[simp]
theorem proj_mapHomeomorph {φ : F ≃ₜ F} {ψ : G ≃ₜ G} (h : F ≃ₜ G)
    (hs : Function.Semiconj h φ ψ) (z : MappingTorus φ) :
    proj ψ (mapHomeomorph h hs z) = proj φ z := by
  obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
  rw [mapHomeomorph_mk]
  simp

/-- The self-homeomorphism `h` semiconjugates `φ` to its conjugate `h * φ * h⁻¹`. -/
private theorem semiconj_conj (h φ : F ≃ₜ F) :
    Function.Semiconj h φ (h * φ * h⁻¹) := by
  intro x
  simp [Homeomorph.mul_apply]

/-- **Conjugate monodromies have homeomorphic mapping tori over the circle.** For a
homeomorphism `h : F ≃ₜ F` and a self-homeomorphism `φ : F ≃ₜ F`, the mapping tori of `φ` and of
its conjugate `h * φ * h⁻¹` are homeomorphic over the circle. -/
def conjHomeomorph (h φ : F ≃ₜ F) :
    MappingTorus φ ≃ₜ MappingTorus (h * φ * h⁻¹) :=
  mapHomeomorph h (semiconj_conj h φ)

/-- The conjugacy homeomorphism acts on cylinder representatives by `[x, t] ↦ [h x, t]`. -/
@[simp]
theorem conjHomeomorph_mk (h φ : F ≃ₜ F) (x : F) (t : ℝ) :
    conjHomeomorph h φ (mk φ x t) = mk (h * φ * h⁻¹) (h x) t := by
  rw [conjHomeomorph, mapHomeomorph_mk]

/-- The conjugacy homeomorphism of mapping tori lies over the circle. -/
@[simp]
theorem proj_conjHomeomorph (h φ : F ≃ₜ F) (z : MappingTorus φ) :
    proj (h * φ * h⁻¹) (conjHomeomorph h φ z) = proj φ z :=
  proj_mapHomeomorph h (semiconj_conj h φ) z

end MappingTorus

end TauCeti
