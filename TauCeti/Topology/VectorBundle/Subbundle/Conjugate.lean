/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Subbundle.LineSplitting
public import TauCeti.Topology.VectorBundle.Riemannian.Conjugate
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Conjugation of subbundle frames and orthogonal line splittings

The image under the native conjugate-linear identity is a complex submodule of the
conjugate fibre. Continuous frames and full orthogonal line splittings conjugate on the
original total-space topology.
-/

public section

noncomputable section

open Bundle Function ComplexConjugate

namespace TauCeti

open Conjugate

variable {B F : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)]

section Frames

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] {ι : Type*}
  {W : Π x, Submodule ℂ (E x)} {X : ι → Π x, E x} {U : Set B}

/-- A native continuous frame becomes one of its complex image in the conjugate bundle. -/
theorem IsSubbundleFrameOn.conjugate (hX : IsSubbundleFrameOn F W X U) :
    IsSubbundleFrameOn (Conjugate F)
      (fun x ↦ (W x).map (toConjₗ (V := E x)).toLinearMap)
      (fun i x ↦ toConj (X i x)) U where
  continuousOn i := by
    simpa only [Function.comp_def, ConjugateBundle.toConjHomeomorph_apply] using
      (ConjugateBundle.toConjHomeomorph F E).continuous.comp_continuousOn (hX.continuousOn i)
  linearIndependent {x} hx := by
    let j : E x →+ Conjugate (E x) :=
      { toFun := toConj, map_zero' := toConj_zero, map_add' := toConj_add }
    exact (hX.linearIndependent hx).map_of_surjective_injectiveₛ (starRingEnd ℂ) j
      (by intro z; exact ⟨star z, star_star z⟩) toConj.injective toConj_smul
  span_eq {x} hx := by
    rw [← hX.span_eq hx, Submodule.map_span, ← Set.range_comp, Function.comp_def]
    simp only [LinearEquiv.coe_toLinearMap, coe_toConjₗ]

/-- Conjugation preserves local frames of any size on the native total-space carrier. -/
theorem HasLocalSubbundleFrames.conjugate (hW : HasLocalSubbundleFrames F ι W) :
    HasLocalSubbundleFrames (Conjugate F) ι
      (fun x ↦ (W x).map (toConjₗ (V := E x)).toLinearMap) := by
  rw [hasLocalSubbundleFrames_iff] at hW ⊢
  intro x
  obtain ⟨U, hU, hx, X, hX⟩ := hW x
  exact ⟨U, hU, hx, _, hX.conjugate⟩

end Frames

section Splitting

variable [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  {n : ℕ} {L : Fin n → Π x, Submodule ℂ (E x)}

/-- Conjugating all lines preserves a full orthogonal splitting, including rank zero. -/
theorem IsOrthogonalLineSplitting.conjugate (hL : IsOrthogonalLineSplitting F L) :
    IsOrthogonalLineSplitting (Conjugate F)
      (fun i x ↦ (L i x).map (toConjₗ (V := E x)).toLinearMap) where
  hasLocalSubbundleFrames i := (hL.hasLocalSubbundleFrames i).conjugate
  pairwise_isOrtho x i j hij := by
    refine Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv ↦ ?_
    rw [Submodule.mem_map_equiv, coe_toConjₗ_symm] at hu hv
    rw [inner_eq_conj,
      Submodule.isOrtho_iff_inner_eq.1 (hL.pairwise_isOrtho x hij) (ofConj u) hu (ofConj v) hv]
    simp
  iSup_eq_top x := by
    rw [← Submodule.map_iSup, hL.iSup_eq_top x]
    exact (Submodule.map_eq_top_iff (e := toConjₗ (V := E x))).2 rfl

end Splitting

end TauCeti
