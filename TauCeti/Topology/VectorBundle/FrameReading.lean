/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Trivialization
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear maps of fibres and their readings in frames

Let `e` and `e'` be linear trivializations of vector bundles `E` and `E'` with model fibres `F` and
`F'`. The reading `Bundle.Trivialization.frameReading` of a linear map `L : E_b → E'_b` is the
continuous linear map `e'_b ∘ L ∘ e_b⁻¹ : F → F'`. Over the base sets of `e` and `e'` nothing is
lost in this reading: it is a linear equivalence between the linear maps `E_b → E'_b` and the
continuous linear maps `F → F'` (`Bundle.Trivialization.frameReadingEquiv`). Readings turn
compositions of maps of fibres into compositions of maps of model fibres
(`Bundle.Trivialization.frameReading_comp`).

## Main definitions

* `Bundle.Trivialization.frameReadingEquiv`: the reading in frames as a linear equivalence.

## Main results

* `Bundle.Trivialization.frameReading_comp`: the reading of a composition.
-/

public section

noncomputable section

open Bundle

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜] (e' : Trivialization F' (π F' E'))
  [e'.IsLinear 𝕜] {b : B}

variable (𝕜) in
/-- **The reading of a composition.** Over the base set of the trivialization `e'` of the middle
bundle, the reading of `L' ∘ L` in the frames of `e`, `e''` is the composition of the readings of
`L'` in the frames of `e'`, `e''` and of `L` in the frames of `e`, `e'`. -/
theorem frameReading_comp [FiniteDimensional 𝕜 F'] {F'' : Type*} [NormedAddCommGroup F'']
    [NormedSpace 𝕜 F''] {E'' : B → Type*} [TopologicalSpace (TotalSpace F'' E'')]
    [∀ b, AddCommMonoid (E'' b)] [∀ b, Module 𝕜 (E'' b)] [∀ b, TopologicalSpace (E'' b)]
    [FiberBundle F'' E''] (e'' : Trivialization F'' (π F'' E'')) [e''.IsLinear 𝕜]
    (hb : b ∈ e'.baseSet) (L' : E' b →ₗ[𝕜] E'' b) (L : E b →ₗ[𝕜] E' b) :
    e.frameReading 𝕜 e'' b (L' ∘ₗ L) =
      e'.frameReading 𝕜 e'' b L' ∘L e.frameReading 𝕜 e' b L := by
  ext v
  rw [frameReading_apply, ContinuousLinearMap.comp_apply, frameReading_apply, frameReading_apply,
    e'.symmL_continuousLinearMapAt hb, LinearMap.comp_apply]

variable (𝕜) in
/-- Over the base sets of linear trivializations `e` and `e'`, the reading
`L ↦ e'_b ∘ L ∘ e_b⁻¹` of linear maps `E_b → E'_b` in the frames of `e` and `e'`, as a linear
equivalence. Its inverse sends `A : F → F'` to `e'_b⁻¹ ∘ A ∘ e_b`. -/
def frameReadingEquiv (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) :
    (E b →ₗ[𝕜] E' b) ≃ₗ[𝕜] F →L[𝕜] F' where
  __ := e.frameReading 𝕜 e' b
  invFun A :=
    (e'.symmL 𝕜 b).toLinearMap ∘ₗ A.toLinearMap ∘ₗ (e.continuousLinearMapAt 𝕜 b).toLinearMap
  left_inv L := by
    ext v
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [frameReading_apply, e'.symmL_continuousLinearMapAt hb', e.symmL_continuousLinearMapAt hb]
  right_inv A := by
    ext v
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
    rw [frameReading_apply]
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [e'.continuousLinearMapAt_symmL hb', e.continuousLinearMapAt_symmL hb]

@[simp]
theorem frameReadingEquiv_apply (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) (L : E b →ₗ[𝕜] E' b) :
    e.frameReadingEquiv 𝕜 e' hb hb' L = e.frameReading 𝕜 e' b L :=
  (rfl)

@[simp]
theorem frameReadingEquiv_symm_apply_apply (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (A : F →L[𝕜] F') (v : E b) :
    (e.frameReadingEquiv 𝕜 e' hb hb').symm A v =
      e'.symmL 𝕜 b (A (e.continuousLinearMapAt 𝕜 b v)) :=
  (rfl)

end Bundle.Trivialization
