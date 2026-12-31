/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.ContinuousSection
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas
import TauCeti.Topology.VectorBundle.ModelFiber

/-!
# Sections of a vector bundle and sections of its atlas

A vector bundle `E` over `B` with model fibre `Fin n → 𝕜`, presented by a Mathlib `VectorBundle`,
has an atlas in `TauCeti.FiniteRankAtlas 𝕜 B`. Its module of continuous sections
`TauCeti.ContinuousSection 𝕜 (Fin n → 𝕜) E` is isomorphic over `C(B, 𝕜)` to the module
`TauCeti.FiniteRankAtlas.Section` of sections of that atlas. If the model fibre is any
finite-dimensional space over a complete field, there is still an atlas whose module of sections is
isomorphic to that of `E`. No condition is imposed on `B`.

## Main definitions

* `TauCeti.ContinuousSection.equivAtlasSection`: the sections of a bundle of rank `n` are the
  sections of its atlas.

## Main results

* `TauCeti.ContinuousSection.exists_equiv_atlasSection`: the module of sections of a bundle with
  finite-dimensional model fibre is isomorphic to the module of sections of some atlas.
-/

public section

open Bundle Module

namespace TauCeti.ContinuousSection

section Homeomorph

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] {A : FiniteRankAtlas 𝕜 B} (e : ∀ x, E x ≃ₗ[𝕜] A.Fiber x)
  (h : TotalSpace F E ≃ₜ TotalSpace Unit A.Fiber) (he : ∀ p, h p = ⟨p.proj, e p.proj p.snd⟩)

/-- Fibrewise linear equivalences forming a homeomorphism of total spaces identify the continuous
sections. -/
private def equivOfHomeomorph : ContinuousSection 𝕜 F E ≃ₗ[C(B, 𝕜)] A.Section where
  toFun s := ⟨fun x ↦ e x (s x), (h.continuous.comp s.continuous).congr fun _ ↦ he _⟩
  invFun s := .mk 𝕜 (fun x ↦ (e x).symm (s x)) <|
    (h.symm.continuous.comp s.continuous).congr fun x ↦ by
      rw [Function.comp_apply, Homeomorph.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  map_add' s t := by ext; simp
  map_smul' c s := by ext; simp
  left_inv s := by ext; simp
  right_inv s := by ext; simp

private theorem equivOfHomeomorph_apply (s : ContinuousSection 𝕜 F E) (x : B) :
    equivOfHomeomorph e h he s x = e x (s x) := rfl

private theorem equivOfHomeomorph_symm_apply (s : A.Section) (x : B) :
    (equivOfHomeomorph e h he).symm s x = (e x).symm (s x) := by
  rw [LinearEquiv.eq_symm_apply, ← equivOfHomeomorph_apply e h he, LinearEquiv.apply_symm_apply]

end Homeomorph

section Atlas

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B] (n : ℕ)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace (Fin n → 𝕜) E)] [FiberBundle (Fin n → 𝕜) E]
  [VectorBundle 𝕜 (Fin n → 𝕜) E]

/-- The continuous sections of a vector bundle with model fibre `Fin n → 𝕜` are the continuous
sections of its atlas, by the preferred chart `FiniteRankBundle.fiberContinuousLinearEquiv` on each
fibre. -/
noncomputable def equivAtlasSection : ContinuousSection 𝕜 (Fin n → 𝕜) E ≃ₗ[C(B, 𝕜)]
    (FiniteRankBundle.ofBundle 𝕜 n E).toAtlas.Section :=
  equivOfHomeomorph
    (fun x ↦ ((FiniteRankBundle.ofBundle 𝕜 n E).fiberContinuousLinearEquiv x).toLinearEquiv)
    ((FiniteRankBundle.ofBundleHomeomorph 𝕜 n E).symm.trans
      (FiniteRankBundle.ofBundle 𝕜 n E).toAtlasHomeomorph) fun p ↦ by
    rw [Homeomorph.trans_apply, FiniteRankBundle.toAtlasHomeomorph_apply,
      FiniteRankBundle.ofBundleHomeomorph_symm_apply]
    -- Both sides are `⟨p.proj, _⟩` with the same chart applied to `p.snd`.
    rfl

@[simp]
theorem equivAtlasSection_apply (s : ContinuousSection 𝕜 (Fin n → 𝕜) E) (x : B) :
    equivAtlasSection 𝕜 n E s x =
      (FiniteRankBundle.ofBundle 𝕜 n E).fiberContinuousLinearEquiv x (s x) :=
  equivOfHomeomorph_apply _ _ _ s x

@[simp]
theorem equivAtlasSection_symm_apply (s : (FiniteRankBundle.ofBundle 𝕜 n E).toAtlas.Section)
    (x : B) : (equivAtlasSection 𝕜 n E).symm s x =
      ((FiniteRankBundle.ofBundle 𝕜 n E).fiberContinuousLinearEquiv x).symm (s x) :=
  equivOfHomeomorph_symm_apply _ _ _ s x

end Atlas

variable (𝕜 F : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {B : Type*}
  [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- For a vector bundle `E` with finite-dimensional model fibre over a complete field there is a
bundle atlas whose module of continuous sections is isomorphic to that of `E` over `C(B, 𝕜)`. -/
theorem exists_equiv_atlasSection :
    ∃ A : FiniteRankAtlas 𝕜 B, Nonempty (ContinuousSection 𝕜 F E ≃ₗ[C(B, 𝕜)] A.Section) := by
  -- Change the model fibre of `E` to `Fin n → 𝕜` and take the atlas of the resulting bundle.
  obtain ⟨_, h_ind, _, _⟩ := VectorBundle.exists_modelFiber_of_continuousLinearEquiv (E := E) F
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : F ≃L[𝕜] (Fin (finrank 𝕜 F) → 𝕜))
  exact ⟨_, ⟨(modelFiberEquiv h_ind).trans (equivAtlasSection 𝕜 (finrank 𝕜 F) E)⟩⟩

end TauCeti.ContinuousSection
