/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Realification.Basic
public import TauCeti.Topology.VectorBundle.Complex.Realification.Hermitian
public import TauCeti.Topology.VectorBundle.Riemannian.Conjugate

/-!
# Continuity of the compatible tensor Hermitian norm

The compatible norm on the actual tensor complexification is continuous on its native total
space. Its squared norm is the sum of the squared norms of the two realification entries.
The norm preserves the original tensor topology, as checked in `Realification.Hermitian`.
-/

public section

noncomputable section

open Bundle
open scoped TensorProduct

namespace TauCeti

variable {B : Type*} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] (E : B → Type*) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

attribute [local instance] realificationRealNormedSpace

omit [IsScalarTower ℝ ℂ F] in
/-- The compatible Hermitian norm is continuous on the actual tensor bundle total space. -/
theorem realificationContinuousFiberNorm :
    letI : ∀ x, IsScalarTower ℝ ℂ (E x) := fun x ↦ by
      let : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ F E x
      infer_instance
    letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] E x) :=
      fun x ↦ realificationHermitianNormedAddCommGroup (E x)
    ContinuousFiberNorm (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) := by
  let : ∀ x, IsScalarTower ℝ ℂ (E x) := fun x ↦ by
    let : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ F E x
    infer_instance
  let : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] E x) :=
    fun x ↦ realificationHermitianNormedAddCommGroup (E x)
  have hc := (FiberBundle.Prod.isInducing_diag (F₁ := F) (E₁ := E)
    (F₂ := Conjugate F) (E₂ := ConjugateBundle E)).continuous.comp
      (complexificationRealificationTotalSpaceHomeomorph F E).continuous
  have h₁ := (ContinuousFiberNorm.continuous_norm (F := F) (E := E)).comp
    (continuous_fst.comp hc)
  have h₂ := (ContinuousFiberNorm.continuous_norm (F := Conjugate F)
    (E := ConjugateBundle E)).comp (continuous_snd.comp hc)
  refine ⟨((h₁.pow 2).add (h₂.pow 2)).sqrt.congr fun p ↦ ?_⟩
  change Real.sqrt (‖(complexificationRealificationEquiv (E p.proj) p.snd).1‖ ^ 2 +
    ‖(complexificationRealificationEquiv (E p.proj) p.snd).2‖ ^ 2) = ‖p.snd‖
  rw [← realificationHermitian_norm_sq, Real.sqrt_sq (norm_nonneg _)]

end TauCeti
