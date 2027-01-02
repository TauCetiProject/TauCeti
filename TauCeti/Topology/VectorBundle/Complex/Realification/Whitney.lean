/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Realification.FiberNorm
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum

/-!
# Native Hermitian Whitney realification

The actual tensor complexification is isomorphic to the native orthogonal Whitney sum
`HermitianSum ℂ E (ConjugateBundle E)`. The compatible tensor metric makes this an isometry,
and the equivalence and its inverse are continuous on the original bundle total spaces.
-/

public section

noncomputable section

open Bundle
open scoped TensorProduct

namespace TauCeti

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

attribute [local instance] realificationRealNormedSpace

/-- The realification equivalence onto the actual orthogonal Whitney sum fibre. -/
@[expose] def realificationHermitianWhitneyEquiv (x : B) :
    ℂ ⊗[ℝ] E x ≃L[ℂ] HermitianSum ℂ E (ConjugateBundle E) x where
  toLinearEquiv := (complexificationRealificationEquiv (E x)).toLinearEquiv
  continuous_toFun := (complexificationRealificationEquiv (E x)).continuous
  continuous_invFun := (complexificationRealificationEquiv (E x)).symm.continuous

omit [TopologicalSpace B] in
/-- The Whitney target has the two prescribed realification fibre entries. -/
theorem realificationHermitianWhitneyEquiv_apply (x : B) (u : ℂ ⊗[ℝ] E x) :
    realificationHermitianWhitneyEquiv x u = complexificationRealificationEquiv (E x) u := rfl

omit [TopologicalSpace B] in
/-- The equivalence on a decomposable tensor has the prescribed scalar action. -/
@[simp] theorem realificationHermitianWhitneyEquiv_tmul (x : B) (z : ℂ) (v : E x) :
    realificationHermitianWhitneyEquiv x (z ⊗ₜ[ℝ] v) = (z • v, z • Conjugate.toConj v) := by
  rw [realificationHermitianWhitneyEquiv_apply, complexificationRealificationEquiv_tmul]

omit [TopologicalSpace B] in
/-- The compatible metric makes the native Whitney equivalence preserve norms. -/
theorem norm_realificationHermitianWhitneyEquiv (x : B) (u : ℂ ⊗[ℝ] E x) :
    letI := realificationHermitianNormedAddCommGroup (E x)
    ‖realificationHermitianWhitneyEquiv x u‖ = ‖u‖ := by
  let := realificationHermitianNormedAddCommGroup (E x)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [HermitianSum.norm_sq_apply, realificationHermitian_norm_sq]
  rfl

omit [IsScalarTower ℝ ℂ F] [ContinuousFiberNorm F E] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- Continuity of the native fibrewise inverse, with the original tensor total-space topology. -/
theorem continuous_realificationHermitianWhitneyEquiv_symm :
    letI : ∀ x, IsScalarTower ℝ ℂ (E x) := fun x ↦ by
      let : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ F E x
      exact Real.isScalarTower (E := E x) (A := ℂ)
    Continuous fun p : TotalSpace (F × Conjugate F) (HermitianSum ℂ E (ConjugateBundle E)) ↦
      TotalSpace.mk' (Complexification F) (E := fun x ↦ ℂ ⊗[ℝ] E x) p.proj
        ((realificationHermitianWhitneyEquiv p.proj).symm p.snd) := by
  let : ∀ x, IsScalarTower ℝ ℂ (E x) := fun x ↦ by
    let : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ F E x
    exact Real.isScalarTower (E := E x) (A := ℂ)
  exact (complexificationRealificationTotalSpaceHomeomorph F E).symm.continuous.congr
    fun p ↦ by rfl

end TauCeti
