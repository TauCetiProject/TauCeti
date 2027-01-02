/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Realification.Fibre
public import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Native coordinates of realification

The realification equivalence intertwines the actual complexified bundle charts with
the original and conjugate charts. Their native coordinate changes are intertwined as well.
-/

public section

noncomputable section

open Bundle
open scoped TensorProduct TauCeti.Complexification

namespace TauCeti

section Model

variable (F : Type*) [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [Module ℂ F] [ContinuousConstSMul ℂ F] [IsScalarTower ℝ ℂ F]

/-- Realification on the Taylor-normed native model of the complexification. -/
@[expose] def complexificationRealificationModelEquiv :
    Complexification F ≃L[ℂ] F × Conjugate F :=
  (tensorContinuousLinearEquivComplexification F).symm.trans
    (complexificationRealificationEquiv F)

theorem complexificationRealificationModelEquiv_apply (z : Complexification F) :
    complexificationRealificationModelEquiv F z =
      (z.re + Complex.I • z.im, Conjugate.toConj (z.re - Complex.I • z.im)) := by
  simp [complexificationRealificationModelEquiv, complexificationRealificationEquiv_apply]

end Model

section BundleCoordinates

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [Module ℝ F]
  [IsScalarTower ℝ ℂ F]

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℂ F E]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

attribute [local instance] realificationRealNormedSpace

section Coordinates

-- The coordinate statement already fixes compatible real and complex actions.
/-- The realification of `E` as a real vector bundle, by restriction of scalars. -/
local instance coordinatesRealVectorBundle : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

/-- The equivalence reads the actual complexified chart in the original and conjugate charts. -/
theorem complexificationRealification_coordinates (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] {x : B} (u : ℂ ⊗[ℝ] E x) :
    letI : ∀ x, IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ F E
    letI : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F E
    complexificationRealificationModelEquiv F
        (e.complexification.continuousLinearMapAt ℂ x u) =
      (e.continuousLinearMapAt ℂ x (complexificationRealificationEquiv (E x) u).1,
        e.conjugate.continuousLinearMapAt ℂ x
          (complexificationRealificationEquiv (E x) u).2) := by
  let : ∀ x, IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ F E
  let : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F E
  classical
  by_cases hx : x ∈ e.baseSet
  · have h (v : E x) : e.continuousLinearMapAt ℝ x v = e.continuousLinearMapAt ℂ x v := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx,
        Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hx]
    have hc (v : Conjugate (E x)) : e.conjugate.continuousLinearMapAt ℂ x v =
        Conjugate.toConj (e.continuousLinearMapAt ℂ x (Conjugate.ofConj v)) := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ e.conjugate (by simpa using hx),
        Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hx]
      simp only [Trivialization.conjugate_apply, ConjugateBundle.toConjHomeomorph_symm_apply]
    rw [complexificationRealificationModelEquiv_apply,
      e.re_continuousLinearMapAt_complexification hx,
      e.im_continuousLinearMapAt_complexification hx, complexificationRealificationEquiv_apply]
    apply Prod.ext
    · simp [h]
    · simp [hc, h]
  · simp [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hx]
    rfl

end Coordinates

end BundleCoordinates

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [Module ℝ F]
  [IsScalarTower ℝ ℂ F]

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℂ F E]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

variable [VectorBundle ℝ F E]

attribute [local instance] realificationRealNormedSpace

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- Realification intertwines the native coordinate transition of the complexification with
the coordinate transitions of the original and conjugate bundles. -/
theorem complexificationRealification_coordChange (e e' : Trivialization F (π F E))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {x : B}
    (z : Complexification F) :
    complexificationRealificationModelEquiv F
        (e.complexification.coordChangeL ℂ e'.complexification x z) =
      (e.coordChangeL ℂ e' x (complexificationRealificationModelEquiv F z).1,
        e.conjugate.coordChangeL ℂ e'.conjugate x
          (complexificationRealificationModelEquiv F z).2) := by
  classical
  by_cases hx : x ∈ e.baseSet ∩ e'.baseSet
  · have hr (v : F) : e.coordChangeL ℝ e' x v = e.coordChangeL ℂ e' x v := by
      rw [Trivialization.coordChangeL_apply e e' hx, Trivialization.coordChangeL_apply e e' hx]
    simp only [← ContinuousLinearEquiv.coe_coe]
    rw [e.coordChangeL_complexification e' hx, Trivialization.coordChangeL_conjugate e e' hx]
    simp [complexificationRealificationModelEquiv_apply, hr, map_add, map_smul]
  · simp [Trivialization.coordChangeL, hx]

end TauCeti
