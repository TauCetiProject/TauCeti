/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.Associator
public import TauCeti.Topology.VectorBundle.Dual
public import TauCeti.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.TensorProduct.Basic

/-!
# Categorical operations and dual-tensor-hom isomorphism for tensor-product bundles

For finite-rank topological vector bundles over a complete nontrivially normed field `𝕜`, this file
constructs the universal property (`ContinuousLinearMap.tensorLift`, `TauCeti.bundleTensorLift`,
`TauCeti.eq_bundleTensorLift_iff`, `TauCeti.continuous_bundleTensorLift_iff`) into any
normed-fibre (not necessarily finite-rank) vector bundle, functoriality
(`ContinuousLinearMap.tensorMap`, `TauCeti.bundleTensorMap`, `TauCeti.bundleTensorCongrHomeomorph`),
symmetry and associativity homeomorphisms, and the dual-tensor-Hom isomorphism
(`TauCeti.bundleDualTensorHomHomeomorph`).

The constant-coordinate Hom-bundle continuity method and total-space homeomorphism arguments follow
Mathlib's Hom-bundle construction in `Mathlib.Topology.VectorBundle.Hom` by Floris van Doorn and
Heather Macbeth.

## References
* J. M. Lee, *Smooth Manifolds* (2nd ed.), Ch. 10; A. Hatcher, *Vector Bundles and K-Theory*, §1.1.
-/

public section
noncomputable section
open Bundle FiberBundle Set Topology
open scoped TensorProduct

namespace TauCeti

section SingleFiberLift
variable {𝕜 V₁ V₂ V₃ : Type*} [NormedField 𝕜]
  [AddCommGroup V₁] [Module 𝕜 V₁] [TopologicalSpace V₁]
  [AddCommGroup V₂] [Module 𝕜 V₂] [TopologicalSpace V₂]
  [AddCommGroup V₃] [Module 𝕜 V₃] [TopologicalSpace V₃]
  [IsTopologicalAddGroup V₃] [ContinuousSMul 𝕜 V₃]
  [TopologicalSpace (V₁ ⊗[𝕜] V₂)] [IsModuleTopology 𝕜 (V₁ ⊗[𝕜] V₂)]

/-- Universal property of the tensor product under the module topology: a continuous bilinear map
`Φ : V₁ →L[𝕜] V₂ →L[𝕜] V₃` lifts to a continuous linear map `V₁ ⊗[𝕜] V₂ →L[𝕜] V₃`. -/
def _root_.ContinuousLinearMap.tensorLift (Φ : V₁ →L[𝕜] V₂ →L[𝕜] V₃) : V₁ ⊗[𝕜] V₂ →L[𝕜] V₃ :=
  ⟨_root_.TensorProduct.lift Φ.toLinearMap₁₂, IsModuleTopology.continuous_of_linearMap _⟩

/-- Applying `ContinuousLinearMap.tensorLift` to a pure tensor `v ⊗ₜ[𝕜] w`. -/
@[simp] theorem _root_.ContinuousLinearMap.tensorLift_tmul (Φ : V₁ →L[𝕜] V₂ →L[𝕜] V₃)
    (v : V₁) (w : V₂) : Φ.tensorLift (v ⊗ₜ[𝕜] w) = Φ v w := by
  simp [ContinuousLinearMap.tensorLift]

/-- The underlying linear map of `ContinuousLinearMap.tensorLift` is `TensorProduct.lift`. -/
@[simp] theorem _root_.ContinuousLinearMap.toLinearMap_tensorLift (Φ : V₁ →L[𝕜] V₂ →L[𝕜] V₃) :
    Φ.tensorLift.toLinearMap = _root_.TensorProduct.lift Φ.toLinearMap₁₂ := (rfl)

/-- A continuous linear map out of `V₁ ⊗[𝕜] V₂` equals `Φ.tensorLift` if and only if it agrees
with `Φ` on pure tensors. -/
theorem _root_.ContinuousLinearMap.eq_tensorLift_iff {Φ : V₁ →L[𝕜] V₂ →L[𝕜] V₃}
    {ψ : V₁ ⊗[𝕜] V₂ →L[𝕜] V₃} : ψ = Φ.tensorLift ↔ ∀ v w, ψ (v ⊗ₜ[𝕜] w) = Φ v w :=
  ⟨fun h v w ↦ by simp [h],
    fun h ↦ ContinuousLinearMap.coe_injective (_root_.TensorProduct.lift.unique h)⟩

end SingleFiberLift

section NormedFiber
variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] {E₁ E₂ E₃ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)]
  [∀ x, IsTopologicalAddGroup (E₃ x)] [∀ x, ContinuousSMul 𝕜 (E₃ x)]
section LiftFiber
variable [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
/-- Fibrewise universal property of the tensor product: a family of continuous bilinear maps
`Φ x : E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x` lifts to continuous linear maps `E₁ x ⊗[𝕜] E₂ x →L[𝕜] E₃ x`. -/
def bundleTensorLift (Φ : ∀ x, E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (x : B) : E₁ x ⊗[𝕜] E₂ x →L[𝕜] E₃ x :=
  (Φ x).tensorLift

/-- Fibrewise `bundleTensorLift` at `x` is `(Φ x).tensorLift`. -/
theorem bundleTensorLift_eq (Φ : ∀ x, E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (x : B) :
    bundleTensorLift Φ x = (Φ x).tensorLift := (rfl)

@[simp] theorem bundleTensorLift_tmul (Φ : ∀ x, E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (x : B)
    (v : E₁ x) (w : E₂ x) : bundleTensorLift Φ x (v ⊗ₜ[𝕜] w) = Φ x v w := by simp [bundleTensorLift]
/-- A continuous linear map out of `E₁ x ⊗[𝕜] E₂ x` equals `bundleTensorLift Φ x` if and only if
it agrees with `Φ x` on pure tensors. -/
theorem eq_bundleTensorLift_iff {Φ : ∀ x, E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x} {x : B}
    {ψ : E₁ x ⊗[𝕜] E₂ x →L[𝕜] E₃ x} :
    ψ = bundleTensorLift Φ x ↔ ∀ v w, ψ (v ⊗ₜ[𝕜] w) = Φ x v w :=
  (Φ x).eq_tensorLift_iff
end LiftFiber
section DualTensorHomFiber
variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
  [∀ x, IsModuleTopology 𝕜 (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
/-- Canonical fibrewise contraction `StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x →L[𝕜] (E₁ x →L[𝕜] E₂ x)`,
sending `φ ⊗ₜ w` to `v ↦ φ v • w`. -/
def bundleDualTensorHom (x : B) : StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x →L[𝕜] (E₁ x →L[𝕜] E₂ x) :=
  -- `ContinuousLinearMap.smulRightLₗ` assumes `[IsNormableSpace 𝕜 (E₂ x)]`.
  ⟨_root_.TensorProduct.lift
    { toFun := ContinuousLinearMap.smulRightₗ
      map_add' := fun _ _ ↦ by ext; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext; simp [mul_smul] },
    IsModuleTopology.continuous_of_linearMap _⟩
@[simp] theorem bundleDualTensorHom_tmul (x : B) (φ : StrongDual 𝕜 (E₁ x)) (w : E₂ x) :
    bundleDualTensorHom (E₁ := E₁) (E₂ := E₂) x (φ ⊗ₜ[𝕜] w) = φ.smulRight w := by
  simp [bundleDualTensorHom]
theorem bundleDualTensorHom_tmul_apply (x : B) (φ : StrongDual 𝕜 (E₁ x)) (w : E₂ x) (v : E₁ x) :
    bundleDualTensorHom (E₁ := E₁) (E₂ := E₂) x (φ ⊗ₜ[𝕜] w) v = φ v • w := by simp
end DualTensorHomFiber
end NormedFiber

section SingleFiberMap
variable {𝕜 V₁ V₁' V₂ V₂' : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup V₁] [Module 𝕜 V₁] [TopologicalSpace V₁]
  [AddCommGroup V₁'] [Module 𝕜 V₁'] [TopologicalSpace V₁']
  [AddCommGroup V₂] [Module 𝕜 V₂] [TopologicalSpace V₂]
  [AddCommGroup V₂'] [Module 𝕜 V₂'] [TopologicalSpace V₂']
  [TopologicalSpace (V₁ ⊗[𝕜] V₂)] [IsModuleTopology 𝕜 (V₁ ⊗[𝕜] V₂)]
  [TopologicalSpace (V₁' ⊗[𝕜] V₂')] [IsModuleTopology 𝕜 (V₁' ⊗[𝕜] V₂')]

/-- Tensor product of two continuous linear maps under the module topology. -/
def _root_.ContinuousLinearMap.tensorMap (f : V₁ →L[𝕜] V₁') (g : V₂ →L[𝕜] V₂') :
    V₁ ⊗[𝕜] V₂ →L[𝕜] V₁' ⊗[𝕜] V₂' :=
  ⟨_root_.TensorProduct.map f.toLinearMap g.toLinearMap, IsModuleTopology.continuous_of_linearMap _⟩

/-- Applying `ContinuousLinearMap.tensorMap` to a pure tensor `v ⊗ₜ[𝕜] w`. -/
@[simp] theorem _root_.ContinuousLinearMap.tensorMap_tmul (f : V₁ →L[𝕜] V₁')
    (g : V₂ →L[𝕜] V₂') (v : V₁) (w : V₂) :
    f.tensorMap g (v ⊗ₜ[𝕜] w) = f v ⊗ₜ[𝕜] g w := by
  simp [ContinuousLinearMap.tensorMap]

/-- The underlying linear map of `ContinuousLinearMap.tensorMap` is `TensorProduct.map`. -/
@[simp] theorem _root_.ContinuousLinearMap.toLinearMap_tensorMap (f : V₁ →L[𝕜] V₁')
    (g : V₂ →L[𝕜] V₂') :
    (f.tensorMap g).toLinearMap = _root_.TensorProduct.map f.toLinearMap g.toLinearMap := (rfl)

/-- The tensor product of two identity continuous linear maps is the identity. -/
@[simp] theorem _root_.ContinuousLinearMap.tensorMap_id :
    (ContinuousLinearMap.id 𝕜 V₁).tensorMap (ContinuousLinearMap.id 𝕜 V₂) =
      ContinuousLinearMap.id 𝕜 (V₁ ⊗[𝕜] V₂) :=
  ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun _root_.TensorProduct.map_id x

/-- Tensor product of continuous linear maps respects composition. -/
theorem _root_.ContinuousLinearMap.tensorMap_comp {V₁'' V₂'' : Type*}
    [AddCommGroup V₁''] [Module 𝕜 V₁''] [TopologicalSpace V₁'']
    [AddCommGroup V₂''] [Module 𝕜 V₂''] [TopologicalSpace V₂'']
    [TopologicalSpace (V₁'' ⊗[𝕜] V₂'')] [IsModuleTopology 𝕜 (V₁'' ⊗[𝕜] V₂'')]
    (f₂ : V₁' →L[𝕜] V₁'') (g₂ : V₂' →L[𝕜] V₂'') (f₁ : V₁ →L[𝕜] V₁') (g₁ : V₂ →L[𝕜] V₂') :
    (f₂.comp f₁).tensorMap (g₂.comp g₁) = (f₂.tensorMap g₂).comp (f₁.tensorMap g₁) :=
  ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun
    (_root_.TensorProduct.map_comp f₂.toLinearMap g₂.toLinearMap f₁.toLinearMap g₁.toLinearMap) x

end SingleFiberMap

section CommRingFiber
variable {𝕜 B : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] {E₁ E₁' E₂ E₂' E₃ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, AddCommGroup (E₁' x)]
  [∀ x, Module 𝕜 (E₁' x)] [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, AddCommGroup (E₂' x)] [∀ x, Module 𝕜 (E₂' x)] [∀ x, AddCommGroup (E₃ x)]
  [∀ x, Module 𝕜 (E₃ x)]
section MapFiber
variable [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₁' x)]
  [∀ x, TopologicalSpace (E₂ x)] [∀ x, TopologicalSpace (E₂' x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₁' x ⊗[𝕜] E₂' x)] [∀ x, IsModuleTopology 𝕜 (E₁' x ⊗[𝕜] E₂' x)]
/-- Fibrewise tensor product of two families of continuous linear maps. -/
def bundleTensorMap (f : ∀ x, E₁ x →L[𝕜] E₁' x) (g : ∀ x, E₂ x →L[𝕜] E₂' x) (x : B) :
    E₁ x ⊗[𝕜] E₂ x →L[𝕜] E₁' x ⊗[𝕜] E₂' x :=
  (f x).tensorMap (g x)

/-- Fibrewise `bundleTensorMap` at `x` is `(f x).tensorMap (g x)`. -/
theorem bundleTensorMap_eq (f : ∀ x, E₁ x →L[𝕜] E₁' x) (g : ∀ x, E₂ x →L[𝕜] E₂' x) (x : B) :
    bundleTensorMap f g x = (f x).tensorMap (g x) := (rfl)

@[simp] theorem bundleTensorMap_tmul (f : ∀ x, E₁ x →L[𝕜] E₁' x) (g : ∀ x, E₂ x →L[𝕜] E₂' x)
    (x : B) (v : E₁ x) (w : E₂ x) :
    bundleTensorMap f g x (v ⊗ₜ[𝕜] w) = f x v ⊗ₜ[𝕜] g x w := by simp [bundleTensorMap]

/-- Fibrewise tensor product of identity maps is the identity on each tensor fibre. -/
@[simp] theorem bundleTensorMap_id (x : B) :
    bundleTensorMap (fun y ↦ ContinuousLinearMap.id 𝕜 (E₁ y))
        (fun y ↦ ContinuousLinearMap.id 𝕜 (E₂ y)) x =
      ContinuousLinearMap.id 𝕜 (E₁ x ⊗[𝕜] E₂ x) := by
  rw [bundleTensorMap_eq, ContinuousLinearMap.tensorMap_id]

/-- Fibrewise tensor product of continuous linear maps respects composition on each fibre. -/
theorem bundleTensorMap_comp {E₁'' E₂'' : B → Type*}
    [∀ x, AddCommGroup (E₁'' x)] [∀ x, Module 𝕜 (E₁'' x)] [∀ x, TopologicalSpace (E₁'' x)]
    [∀ x, AddCommGroup (E₂'' x)] [∀ x, Module 𝕜 (E₂'' x)] [∀ x, TopologicalSpace (E₂'' x)]
    [∀ x, TopologicalSpace (E₁'' x ⊗[𝕜] E₂'' x)] [∀ x, IsModuleTopology 𝕜 (E₁'' x ⊗[𝕜] E₂'' x)]
    (f₂ : ∀ x, E₁' x →L[𝕜] E₁'' x) (g₂ : ∀ x, E₂' x →L[𝕜] E₂'' x)
    (f₁ : ∀ x, E₁ x →L[𝕜] E₁' x) (g₁ : ∀ x, E₂ x →L[𝕜] E₂' x) (x : B) :
    bundleTensorMap (fun y ↦ (f₂ y).comp (f₁ y)) (fun y ↦ (g₂ y).comp (g₁ y)) x =
      (bundleTensorMap f₂ g₂ x).comp (bundleTensorMap f₁ g₁ x) := by
  rw [bundleTensorMap_eq, bundleTensorMap_eq, bundleTensorMap_eq,
    ContinuousLinearMap.tensorMap_comp]
variable (e₁ : ∀ x, E₁ x ≃L[𝕜] E₁' x) (e₂ : ∀ x, E₂ x ≃L[𝕜] E₂' x)
/-- Fibrewise continuous linear equivalence of tensor products induced by two families of
continuous linear equivalences. -/
def bundleTensorCongr (x : B) : (E₁ x ⊗[𝕜] E₂ x) ≃L[𝕜] (E₁' x ⊗[𝕜] E₂' x) :=
  (_root_.TensorProduct.congr (e₁ x).toLinearEquiv
    (e₂ x).toLinearEquiv).toContinuousLinearEquivOfIsModuleTopology
@[simp] theorem bundleTensorCongr_toContinuousLinearMap (x : B) :
    (bundleTensorCongr e₁ e₂ x).toContinuousLinearMap = bundleTensorMap
      (fun y ↦ (e₁ y).toContinuousLinearMap) (fun y ↦ (e₂ y).toContinuousLinearMap) x :=
  ContinuousLinearMap.ext <| LinearMap.congr_fun <| _root_.TensorProduct.ext' fun _ _ ↦ by
    simp [bundleTensorCongr, bundleTensorMap]
@[simp] theorem bundleTensorCongr_tmul (x : B) (v : E₁ x) (w : E₂ x) :
    bundleTensorCongr e₁ e₂ x (v ⊗ₜ[𝕜] w) = e₁ x v ⊗ₜ[𝕜] e₂ x w := by simp [bundleTensorCongr]
@[simp] theorem bundleTensorCongr_symm (x : B) : (bundleTensorCongr e₁ e₂ x).symm =
    bundleTensorCongr (fun y ↦ (e₁ y).symm) (fun y ↦ (e₂ y).symm) x := by simp [bundleTensorCongr]
end MapFiber
section CommFiber
variable [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₁ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₁ x)]
/-- Fibrewise symmetry `(E₁ x ⊗[𝕜] E₂ x) ≃L[𝕜] (E₂ x ⊗[𝕜] E₁ x)` under the module topology. -/
def bundleTensorCommEquiv (x : B) : (E₁ x ⊗[𝕜] E₂ x) ≃L[𝕜] (E₂ x ⊗[𝕜] E₁ x) :=
  (_root_.TensorProduct.comm 𝕜 (E₁ x) (E₂ x)).toContinuousLinearEquivOfIsModuleTopology
@[simp] theorem bundleTensorCommEquiv_tmul (x : B) (v : E₁ x) (w : E₂ x) :
    bundleTensorCommEquiv (E₁ := E₁) (E₂ := E₂) x (v ⊗ₜ[𝕜] w) = w ⊗ₜ[𝕜] v := by
  simp [bundleTensorCommEquiv]
@[simp] theorem bundleTensorCommEquiv_symm (x : B) :
    (bundleTensorCommEquiv (𝕜 := 𝕜) (E₁ := E₁) (E₂ := E₂) x).symm =
      bundleTensorCommEquiv (𝕜 := 𝕜) (E₁ := E₂) (E₂ := E₁) x := by simp [bundleTensorCommEquiv]
end CommFiber
section AssocFiber
variable [∀ x, TopologicalSpace ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, IsModuleTopology 𝕜 ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]
  [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]
/-- Fibrewise associativity `((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x) ≃L[𝕜] (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))`
under the module topology. -/
def bundleTensorAssocEquiv (x : B) :
    ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x) ≃L[𝕜] (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x)) :=
  (_root_.TensorProduct.assoc 𝕜 (E₁ x) (E₂ x) (E₃ x)).toContinuousLinearEquivOfIsModuleTopology
@[simp] theorem bundleTensorAssocEquiv_tmul (x : B) (u : E₁ x) (v : E₂ x) (w : E₃ x) :
    bundleTensorAssocEquiv (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) x ((u ⊗ₜ[𝕜] v) ⊗ₜ[𝕜] w) =
      u ⊗ₜ[𝕜] (v ⊗ₜ[𝕜] w) := by simp [bundleTensorAssocEquiv]
@[simp] theorem bundleTensorAssocEquiv_symm_tmul (x : B) (u : E₁ x) (v : E₂ x) (w : E₃ x) :
    (bundleTensorAssocEquiv (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) x).symm (u ⊗ₜ[𝕜] (v ⊗ₜ[𝕜] w)) =
      (u ⊗ₜ[𝕜] v) ⊗ₜ[𝕜] w := by simp [bundleTensorAssocEquiv, _root_.TensorProduct.assoc_symm_tmul]
end AssocFiber
end CommRingFiber

section BundleOperations
variable {𝕜 B M F₁ : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [TopologicalSpace B] [TopologicalSpace M] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [FiniteDimensional 𝕜 F₁] {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle 𝕜 F₁ E₁] {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [FiniteDimensional 𝕜 F₂] {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜 F₂ E₂]
local notation "PF₁F₂" => ProjectiveTensor 𝕜 F₁ F₂
local notation "TE₁E₂" => fun x : B ↦ E₁ x ⊗[𝕜] E₂ x

section LiftBundle
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] {E₃ : B → Type*}
  [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)]
  [∀ x, IsTopologicalAddGroup (E₃ x)] [∀ x, ContinuousSMul 𝕜 (E₃ x)]
  [TopologicalSpace (TotalSpace F₃ E₃)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

/-- In preferred frames at `a`, the coordinate expression of `bundleTensorLift Φ` is
`ProjectiveTensor.liftIsometry` applied to the coordinate expression of `Φ`. -/
theorem bundleTensorLift_inCoordinates (Φ : ∀ x, E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (a x : B)
    (hx₁ : x ∈ (trivializationAt F₁ E₁ a).baseSet) (hx₂ : x ∈ (trivializationAt F₂ E₂ a).baseSet)
    (hx₃ : x ∈ (trivializationAt F₃ E₃ a).baseSet) :
    ContinuousLinearMap.inCoordinates PF₁F₂ TE₁E₂ F₃ E₃ a x a x (bundleTensorLift Φ x) =
      ProjectiveTensor.liftIsometry 𝕜 F₁ F₂ F₃ (ContinuousLinearMap.inCoordinates F₁ E₁
        (F₂ →L[𝕜] F₃) (fun y ↦ E₂ y →L[𝕜] E₃ y) a x a x (Φ x)) := by
  refine ProjectiveTensor.continuousLinearMap_ext fun v w ↦ ?_
  have hx₁₂ : x ∈ (trivializationAt PF₁F₂ TE₁E₂ a).baseSet := by simpa using ⟨hx₁, hx₂⟩
  rw [ProjectiveTensor.liftIsometry_apply_tmul, inCoordinates_apply_eq₂ hx₁ hx₂ hx₃]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_apply (R := 𝕜) _ hx₁₂,
    tensorProduct_trivializationAt_symm_apply_tmul hx₁ hx₂, bundleTensorLift_tmul,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hx₃,
    Trivialization.coe_linearMapAt_of_mem _ hx₃]

/-- Around `a`, the coordinate expression of `bundleTensorLift Φ` agrees eventually with
`ProjectiveTensor.liftIsometry` applied to the coordinate expression of `Φ`. -/
theorem bundleTensorLift_inCoordinates_eventuallyEq (Φ : ∀ x, E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (a : B) :
    (fun x ↦ ContinuousLinearMap.inCoordinates PF₁F₂ TE₁E₂ F₃ E₃ a x a x
      (bundleTensorLift Φ x)) =ᶠ[𝓝 a]
      (ProjectiveTensor.liftIsometry 𝕜 F₁ F₂ F₃ ∘ fun x ↦ ContinuousLinearMap.inCoordinates F₁ E₁
        (F₂ →L[𝕜] F₃) (fun y ↦ E₂ y →L[𝕜] E₃ y) a x a x (Φ x)) := by
  filter_upwards [(trivializationAt F₁ E₁ a).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ..),
    (trivializationAt F₂ E₂ a).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..),
    (trivializationAt F₃ E₃ a).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..)] with x
  exact bundleTensorLift_inCoordinates Φ a x

/-- Universal property of the tensor-product bundle on continuous Hom-bundle sections into any
normed-fibre (not necessarily finite-rank) target bundle `E₃`. -/
theorem continuous_bundleTensorLift_iff (Φ : ∀ x, E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) :
    Continuous (fun x ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] F₃)
      (E := fun y ↦ TE₁E₂ y →L[𝕜] E₃ y) x (bundleTensorLift Φ x)) ↔
      Continuous (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂ →L[𝕜] F₃)
        (E := fun y ↦ E₁ y →L[𝕜] E₂ y →L[𝕜] E₃ y) x (Φ x)) := by
  simp only [continuous_iff_continuousAt, continuousAt_hom_bundle]
  refine forall_congr' fun a ↦ and_congr_right fun _ ↦ ?_
  let L := ProjectiveTensor.liftIsometry 𝕜 F₁ F₂ F₃
  have hev := bundleTensorLift_inCoordinates_eventuallyEq (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) Φ a
  exact ⟨fun h ↦ (L.symm.continuous.continuousAt.comp (h.congr hev)).congr
      (Filter.Eventually.of_forall fun _ ↦ L.symm_apply_apply _),
    fun h ↦ (L.continuous.continuousAt.comp h).congr hev.symm⟩
end LiftBundle

section MapBundle
variable {F₁' F₂' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] [FiniteDimensional 𝕜 F₁']
  [NormedAddCommGroup F₂'] [NormedSpace 𝕜 F₂'] [FiniteDimensional 𝕜 F₂'] {E₁' E₂' : B → Type*}
  [∀ x, AddCommGroup (E₁' x)] [∀ x, Module 𝕜 (E₁' x)] [∀ x, TopologicalSpace (E₁' x)]
  [TopologicalSpace (TotalSpace F₁' E₁')] [FiberBundle F₁' E₁'] [VectorBundle 𝕜 F₁' E₁']
  [∀ x, AddCommGroup (E₂' x)] [∀ x, Module 𝕜 (E₂' x)] [∀ x, TopologicalSpace (E₂' x)]
  [TopologicalSpace (TotalSpace F₂' E₂')] [FiberBundle F₂' E₂'] [VectorBundle 𝕜 F₂' E₂']
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₁' x ⊗[𝕜] E₂' x)] [∀ x, IsModuleTopology 𝕜 (E₁' x ⊗[𝕜] E₂' x)]
local notation "PF₁'F₂'" => ProjectiveTensor 𝕜 F₁' F₂'
local notation "TE₁'E₂'" => fun x : B ↦ E₁' x ⊗[𝕜] E₂' x

/-- In preferred frames at `a`, `bundleTensorMap f g` reads in coordinates as
`ProjectiveTensor.mapL` of the coordinate expressions of `f` and `g`. -/
theorem bundleTensorMap_inCoordinates (f : ∀ x, E₁ x →L[𝕜] E₁' x) (g : ∀ x, E₂ x →L[𝕜] E₂' x)
    (a x : B) (hx₁ : x ∈ (trivializationAt F₁ E₁ a).baseSet)
    (hx₁' : x ∈ (trivializationAt F₁' E₁' a).baseSet)
    (hx₂ : x ∈ (trivializationAt F₂ E₂ a).baseSet)
    (hx₂' : x ∈ (trivializationAt F₂' E₂' a).baseSet) :
    ContinuousLinearMap.inCoordinates PF₁F₂ TE₁E₂ PF₁'F₂' TE₁'E₂' a x a x (bundleTensorMap f g x) =
      ProjectiveTensor.mapL (ContinuousLinearMap.inCoordinates F₁ E₁ F₁' E₁' a x a x (f x))
        (ContinuousLinearMap.inCoordinates F₂ E₂ F₂' E₂' a x a x (g x)) := by
  refine ProjectiveTensor.continuousLinearMap_ext fun v w ↦ ?_
  have hx₁₂ : x ∈ (trivializationAt PF₁F₂ TE₁E₂ a).baseSet := by simpa using ⟨hx₁, hx₂⟩
  have hx₁₂' : x ∈ (trivializationAt PF₁'F₂' TE₁'E₂' a).baseSet := by simpa using ⟨hx₁', hx₂'⟩
  simp only [ProjectiveTensor.mapL_tmul, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_apply (R := 𝕜) _ hx₁₂,
    tensorProduct_trivializationAt_symm_apply_tmul hx₁ hx₂]
  simp [bundleTensorMap_tmul, Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hx₁₂',
    tensorProduct_trivializationAt_apply, hx₁, hx₁', hx₂, hx₂']

/-- Along a base map `b : M → B` continuous within `s` at `x₀`, the coordinate expression of
`bundleTensorMap f g (b m)` centred at `b x₀` agrees eventually on `𝓝[s] x₀` with
`ProjectiveTensor.mapLBilinear` applied to the coordinate expressions of `f` and `g`. -/
theorem bundleTensorMap_inCoordinates_eventuallyEq {b : M → B}
    (f : ∀ x, E₁ x →L[𝕜] E₁' x) (g : ∀ x, E₂ x →L[𝕜] E₂' x) {s : Set M} {x₀ : M}
    (hb : ContinuousWithinAt b s x₀) :
    (fun m ↦ ContinuousLinearMap.inCoordinates PF₁F₂ TE₁E₂ PF₁'F₂' TE₁'E₂'
      (b x₀) (b m) (b x₀) (b m) (bundleTensorMap f g (b m))) =ᶠ[𝓝[s] x₀]
      fun m ↦ ProjectiveTensor.mapLBilinear 𝕜 F₁ F₁' F₂ F₂'
        (ContinuousLinearMap.inCoordinates F₁ E₁ F₁' E₁' (b x₀) (b m) (b x₀) (b m) (f (b m)))
        (ContinuousLinearMap.inCoordinates F₂ E₂ F₂' E₂' (b x₀) (b m) (b x₀) (b m) (g (b m))) := by
  filter_upwards [hb.preimage_mem_nhdsWithin <| Filter.inter_mem
    (Filter.inter_mem
      ((trivializationAt F₁ E₁ (b x₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..))
      ((trivializationAt F₁' E₁' (b x₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..)))
    (Filter.inter_mem
      ((trivializationAt F₂ E₂ (b x₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..))
      ((trivializationAt F₂' E₂' (b x₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..)))]
    with m hm
  exact (bundleTensorMap_inCoordinates f g (b x₀) (b m) hm.1.1 hm.1.2 hm.2.1 hm.2.2).trans
    (ProjectiveTensor.mapLBilinear_apply _ _).symm

variable [∀ x, IsTopologicalAddGroup (E₁' x)] [∀ x, ContinuousSMul 𝕜 (E₁' x)]
  [∀ x, IsTopologicalAddGroup (E₂' x)] [∀ x, ContinuousSMul 𝕜 (E₂' x)]
local notation "LE₁" => fun y : B ↦ E₁ y →L[𝕜] E₁' y
local notation "LE₂" => fun y : B ↦ E₂ y →L[𝕜] E₂' y

/-- If two Hom-bundle sections `f` and `g` along `b` are continuous within `s` at `x₀`, so is their
fibrewise tensor product `bundleTensorMap f g`. -/
theorem continuousWithinAt_bundleTensorMap {b : M → B}
    {f : ∀ x, E₁ x →L[𝕜] E₁' x} {g : ∀ x, E₂ x →L[𝕜] E₂' x} {s : Set M} {x₀ : M}
    (hf : ContinuousWithinAt (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁') (E := LE₁) (b m) (f (b m)))
      s x₀)
    (hg : ContinuousWithinAt (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₂') (E := LE₂) (b m) (g (b m)))
      s x₀) :
    ContinuousWithinAt (fun m ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] PF₁'F₂')
      (E := fun y ↦ TE₁E₂ y →L[𝕜] TE₁'E₂' y) (b m) (bundleTensorMap f g (b m))) s x₀ := by
  simp only [continuousWithinAt_hom_bundle] at hf hg ⊢
  let M' := ProjectiveTensor.mapLBilinear 𝕜 F₁ F₁' F₂ F₂'
  refine ⟨hf.1, ((M'.continuous.continuousAt.comp_continuousWithinAt hf.2).clm_apply
    hg.2).congr_of_eventuallyEq_insert ?_⟩
  exact bundleTensorMap_inCoordinates_eventuallyEq (F₁ := F₁) (F₁' := F₁') (F₂ := F₂) (F₂' := F₂')
    f g hf.1.insert

/-- The fibrewise tensor product `bundleTensorMap f g` of two continuous Hom-bundle sections is a
continuous Hom-bundle section. -/
theorem continuous_bundleTensorMap {f : ∀ x, E₁ x →L[𝕜] E₁' x} {g : ∀ x, E₂ x →L[𝕜] E₂' x}
    (hf : Continuous (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁') (E := LE₁) x (f x)))
    (hg : Continuous (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₂') (E := LE₂) x (g x))) :
    Continuous (fun x ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] PF₁'F₂')
      (E := fun y ↦ TE₁E₂ y →L[𝕜] TE₁'E₂' y) x (bundleTensorMap f g x)) :=
  continuous_iff_continuousAt.2 fun _ ↦ (continuousWithinAt_univ _ _).1 <|
    continuousWithinAt_bundleTensorMap (b := id)
      hf.continuousAt.continuousWithinAt hg.continuousAt.continuousWithinAt

variable (e₁ : ∀ x, E₁ x ≃L[𝕜] E₁' x) (e₂ : ∀ x, E₂ x ≃L[𝕜] E₂' x)
  (he₁ : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₁' p.proj (e₁ p.proj p.snd)))
  (he₂ : Continuous (fun p : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₂' p.proj (e₂ p.proj p.snd)))

/-- Homeomorphism of tensor-product total spaces induced by two continuous families of fibrewise
linear equivalences. Continuity of the inverse follows automatically from finite rank. -/
def bundleTensorCongrHomeomorph : TotalSpace PF₁F₂ TE₁E₂ ≃ₜ TotalSpace PF₁'F₂' TE₁'E₂' :=
  bundleHomeomorphOfHom (bundleTensorCongr e₁ e₂) <| by
    simpa only [bundleTensorCongr_toContinuousLinearMap] using continuous_bundleTensorMap
      ((continuous_hom_bundle_iff (fun x ↦ (e₁ x).toContinuousLinearMap)).2 he₁)
      ((continuous_hom_bundle_iff (fun x ↦ (e₂ x).toContinuousLinearMap)).2 he₂)

@[simp] theorem bundleTensorCongrHomeomorph_apply (p : TotalSpace PF₁F₂ TE₁E₂) :
    bundleTensorCongrHomeomorph e₁ e₂ he₁ he₂ p = ⟨p.proj, bundleTensorCongr e₁ e₂ p.proj p.snd⟩
        := by
  rw [bundleTensorCongrHomeomorph, bundleHomeomorphOfHom_apply]

@[simp] theorem bundleTensorCongrHomeomorph_symm_apply (p : TotalSpace PF₁'F₂' TE₁'E₂') :
    (bundleTensorCongrHomeomorph e₁ e₂ he₁ he₂).symm p =
      ⟨p.proj, (bundleTensorCongr e₁ e₂ p.proj).symm p.snd⟩ := by
  rw [bundleTensorCongrHomeomorph, bundleHomeomorphOfHom_symm_apply]
end MapBundle

section CommBundle
variable [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₁ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₁ x)]
local notation "PF₂F₁" => ProjectiveTensor 𝕜 F₂ F₁
local notation "TE₂E₁" => fun x : B ↦ E₂ x ⊗[𝕜] E₁ x

/-- In preferred frames at `a`, `bundleTensorCommEquiv` reads in coordinates as the constant
isometry `ProjectiveTensor.comm 𝕜 F₁ F₂`. -/
theorem bundleTensorCommEquiv_inCoordinates (a x : B) (hx₁ : x ∈ (trivializationAt F₁ E₁ a).baseSet)
    (hx₂ : x ∈ (trivializationAt F₂ E₂ a).baseSet) :
    ContinuousLinearMap.inCoordinates PF₁F₂ TE₁E₂ PF₂F₁ TE₂E₁ a x a x
      (bundleTensorCommEquiv x).toContinuousLinearMap =
      (ProjectiveTensor.comm 𝕜 F₁ F₂).toLinearIsometry.toContinuousLinearMap := by
  refine ProjectiveTensor.continuousLinearMap_ext fun v w ↦ ?_
  have hx₁₂ : x ∈ (trivializationAt PF₁F₂ TE₁E₂ a).baseSet := by simpa using ⟨hx₁, hx₂⟩
  have hx₂₁ : x ∈ (trivializationAt PF₂F₁ TE₂E₁ a).baseSet := by simpa using ⟨hx₂, hx₁⟩
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ProjectiveTensor.comm_tmul, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_apply (R := 𝕜) _ hx₁₂,
    tensorProduct_trivializationAt_symm_apply_tmul hx₁ hx₂]
  simp [ContinuousLinearEquiv.coe_coe, bundleTensorCommEquiv_tmul,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hx₂₁,
    tensorProduct_trivializationAt_apply, Trivialization.linearMapAt_symm _ hx₁,
    Trivialization.linearMapAt_symm _ hx₂]

/-- The fibrewise symmetry equivalence `bundleTensorCommEquiv` forms a continuous section of the
Hom bundle `(E₁ ⊗ E₂) →L (E₂ ⊗ E₁)`. -/
theorem continuous_bundleTensorCommEquiv :
    Continuous (fun x ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] PF₂F₁) (E := fun y ↦ TE₁E₂ y →L[𝕜] TE₂E₁ y)
      x (bundleTensorCommEquiv x).toContinuousLinearMap) :=
  continuous_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ (ProjectiveTensor.comm 𝕜 F₁ F₂).toLinearIsometry.toContinuousLinearMap)
    fun a x hx₁₂ _ ↦ by
      rw [tensorProduct_trivializationAt_baseSet] at hx₁₂
      exact bundleTensorCommEquiv_inCoordinates a x hx₁₂.1 hx₁₂.2

variable (F₁ E₁ F₂ E₂) in
/-- Canonical symmetry homeomorphism between the total spaces of `E₁ ⊗ E₂` and `E₂ ⊗ E₁`. -/
def bundleTensorCommHomeomorph : TotalSpace PF₁F₂ TE₁E₂ ≃ₜ TotalSpace PF₂F₁ TE₂E₁ :=
  bundleHomeomorphOfHom bundleTensorCommEquiv continuous_bundleTensorCommEquiv

@[simp] theorem bundleTensorCommHomeomorph_apply (p : TotalSpace PF₁F₂ TE₁E₂) :
    bundleTensorCommHomeomorph F₁ E₁ F₂ E₂ p = ⟨p.proj, bundleTensorCommEquiv p.proj p.snd⟩ := by
  rw [bundleTensorCommHomeomorph, bundleHomeomorphOfHom_apply]

@[simp] theorem bundleTensorCommHomeomorph_symm_apply (p : TotalSpace PF₂F₁ TE₂E₁) :
    (bundleTensorCommHomeomorph F₁ E₁ F₂ E₂).symm p =
      ⟨p.proj, (bundleTensorCommEquiv p.proj).symm p.snd⟩ := by
  rw [bundleTensorCommHomeomorph, bundleHomeomorphOfHom_symm_apply]
end CommBundle

section AssocBundle
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] [FiniteDimensional 𝕜 F₃]
  {E₃ : B → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)]
  [TopologicalSpace (TotalSpace F₃ E₃)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₃ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, IsModuleTopology 𝕜 ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]
  [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]
local notation "PAssocL" => ProjectiveTensor 𝕜 (ProjectiveTensor 𝕜 F₁ F₂) F₃
local notation "PAssocR" => ProjectiveTensor 𝕜 F₁ (ProjectiveTensor 𝕜 F₂ F₃)
local notation "TAssocL" => fun x : B ↦ (E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x
local notation "TAssocR" => fun x : B ↦ E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x)

/-- In preferred frames at `a`, `bundleTensorAssocEquiv` reads in coordinates as the constant
isometry `ProjectiveTensor.assoc 𝕜 F₁ F₂ F₃`. -/
theorem bundleTensorAssocEquiv_inCoordinates (a x : B)
    (hx₁ : x ∈ (trivializationAt F₁ E₁ a).baseSet) (hx₂ : x ∈ (trivializationAt F₂ E₂ a).baseSet)
    (hx₃ : x ∈ (trivializationAt F₃ E₃ a).baseSet) :
    ContinuousLinearMap.inCoordinates PAssocL TAssocL PAssocR TAssocR a x a x
      (bundleTensorAssocEquiv x).toContinuousLinearMap =
      (ProjectiveTensor.assoc 𝕜 F₁ F₂ F₃).toLinearIsometry.toContinuousLinearMap := by
  refine ProjectiveTensor.continuousLinearMap_ext fun ⟨uv⟩ w ↦ ?_
  induction uv using _root_.TensorProduct.inductionOn with
  | tmul u v =>
      have hx₁₂ : x ∈ (trivializationAt PF₁F₂ TE₁E₂ a).baseSet := by simpa using ⟨hx₁, hx₂⟩
      have hx₂₃ : x ∈ (trivializationAt (ProjectiveTensor 𝕜 F₂ F₃)
          (fun y ↦ E₂ y ⊗[𝕜] E₃ y) a).baseSet := by simpa using ⟨hx₂, hx₃⟩
      have hx_l : x ∈ (trivializationAt PAssocL TAssocL a).baseSet :=
        by simpa using ⟨⟨hx₁, hx₂⟩, hx₃⟩
      have hx_r : x ∈ (trivializationAt PAssocR TAssocR a).baseSet := by simpa using ⟨hx₁, hx₂, hx₃⟩
      simp only [LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, ProjectiveTensor.assoc_tmul,
        ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
      rw [Trivialization.symmL_apply _ hx_l,
        tensorProduct_trivializationAt_symm_apply_tmul hx₁₂ hx₃,
        tensorProduct_trivializationAt_symm_apply_tmul hx₁ hx₂]
      simp [ContinuousLinearEquiv.coe_coe, bundleTensorAssocEquiv_tmul,
        Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hx_r,
        tensorProduct_trivializationAt_apply, Trivialization.linearMapAt_def_of_mem _ hx₂₃,
        Trivialization.linearMapAt_symm _ hx₁, Trivialization.linearMapAt_symm _ hx₂,
        Trivialization.linearMapAt_symm _ hx₃]
  | add p q hp hq =>
      have hsplit : (⟨(⟨p + q⟩ : PF₁F₂) ⊗ₜ[𝕜] w⟩ : PAssocL) =
          ⟨(⟨p⟩ : PF₁F₂) ⊗ₜ[𝕜] w⟩ + ⟨(⟨q⟩ : PF₁F₂) ⊗ₜ[𝕜] w⟩ := by
        rw [ProjectiveTensor.mk_add, TensorProduct.add_tmul, ProjectiveTensor.mk_add]
      rw [hsplit, map_add, map_add, hp, hq]

/-- The fibrewise associativity equivalence `bundleTensorAssocEquiv` forms a continuous section of
the Hom bundle `((E₁ ⊗ E₂) ⊗ E₃) →L (E₁ ⊗ (E₂ ⊗ E₃))`. -/
theorem continuous_bundleTensorAssocEquiv :
    Continuous (fun x ↦ TotalSpace.mk' (PAssocL →L[𝕜] PAssocR)
      (E := fun y ↦ TAssocL y →L[𝕜] TAssocR y) x
      (bundleTensorAssocEquiv x).toContinuousLinearMap) :=
  continuous_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ (ProjectiveTensor.assoc 𝕜 F₁ F₂ F₃).toLinearIsometry.toContinuousLinearMap)
    fun a x hx_l _ ↦ by
      rw [tensorProduct_trivializationAt_baseSet, tensorProduct_trivializationAt_baseSet] at hx_l
      exact bundleTensorAssocEquiv_inCoordinates a x hx_l.1.1 hx_l.1.2 hx_l.2

variable (F₁ E₁ F₂ E₂ F₃ E₃) in
/-- Canonical associativity homeomorphism between the total spaces of `(E₁ ⊗ E₂) ⊗ E₃` and
`E₁ ⊗ (E₂ ⊗ E₃)`. -/
def bundleTensorAssocHomeomorph : TotalSpace PAssocL TAssocL ≃ₜ TotalSpace PAssocR TAssocR :=
  bundleHomeomorphOfHom bundleTensorAssocEquiv continuous_bundleTensorAssocEquiv

@[simp] theorem bundleTensorAssocHomeomorph_apply (p : TotalSpace PAssocL TAssocL) :
    bundleTensorAssocHomeomorph F₁ E₁ F₂ E₂ F₃ E₃ p =
      ⟨p.proj, bundleTensorAssocEquiv p.proj p.snd⟩ := by
  rw [bundleTensorAssocHomeomorph, bundleHomeomorphOfHom_apply]

@[simp] theorem bundleTensorAssocHomeomorph_symm_apply (p : TotalSpace PAssocR TAssocR) :
    (bundleTensorAssocHomeomorph F₁ E₁ F₂ E₂ F₃ E₃).symm p =
      ⟨p.proj, (bundleTensorAssocEquiv p.proj).symm p.snd⟩ := by
  rw [bundleTensorAssocHomeomorph, bundleHomeomorphOfHom_symm_apply]
end AssocBundle

section DualTensorHomBundle
variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
  [∀ x, IsModuleTopology 𝕜 (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
local notation "PDual" => ProjectiveTensor 𝕜 (StrongDual 𝕜 F₁) F₂
local notation "TDual" => fun x : B ↦ StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x
local notation "LE₁E₂" => fun x : B ↦ E₁ x →L[𝕜] E₂ x

/-- In preferred frames at `a`, `bundleDualTensorHom` reads in coordinates as the constant operator
`ProjectiveTensor.toOperator 𝕜 F₁ F₂`. -/
theorem bundleDualTensorHom_inCoordinates (a x : B) (hx₁ : x ∈ (trivializationAt F₁ E₁ a).baseSet)
    (hx₂ : x ∈ (trivializationAt F₂ E₂ a).baseSet) :
    ContinuousLinearMap.inCoordinates PDual TDual (F₁ →L[𝕜] F₂) LE₁E₂ a x a x
      (bundleDualTensorHom x) = ProjectiveTensor.toOperator 𝕜 F₁ F₂ := by
  have hx_d := (mem_dual_trivializationAt_baseSet (𝕜 := 𝕜) E₁ a).2 hx₁
  have hx_tp : x ∈ (trivializationAt PDual TDual a).baseSet := by simpa using ⟨hx₁, hx₂⟩
  have hx_hom : x ∈ (trivializationAt (F₁ →L[𝕜] F₂) LE₁E₂ a).baseSet := by simpa using ⟨hx₁, hx₂⟩
  rw [ContinuousLinearMap.inCoordinates_eq hx_tp hx_hom]
  refine ProjectiveTensor.continuousLinearMap_ext fun φ w ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ProjectiveTensor.toOperator_tmul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_symm_apply, Trivialization.continuousLinearEquivAt_apply]
  rw [tensorProduct_trivializationAt_symm_apply_tmul hx_d hx₂,
    hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates_eq hx₁ hx₂]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_symm_apply, bundleDualTensorHom_tmul_apply, map_smul,
    dual_trivializationAt_symm_apply E₁ a hx₁ φ v, Trivialization.continuousLinearEquivAt_apply,
    (trivializationAt F₂ E₂ a).apply_mk_symm hx₂]

/-- The total-space map from `StrongDual 𝕜 E₁ ⊗ E₂` to `E₁ →L E₂` induced by `bundleDualTensorHom`
is continuous. -/
theorem continuous_bundleDualTensorHom :
    Continuous (fun p : TotalSpace PDual TDual ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := LE₁E₂)
      p.proj (bundleDualTensorHom p.proj p.snd)) :=
  have : ∀ x, ContinuousAdd (E₁ x →L[𝕜] E₂ x) := fun _ ↦ inferInstance
  (continuous_hom_bundle_iff (F₁ := PDual) (F₂ := F₁ →L[𝕜] F₂) (E₁ := TDual) (E₂ := LE₁E₂)
    (bundleDualTensorHom (𝕜 := 𝕜))).1 <| continuous_hom_bundle_of_inCoordinates_eq_const
      (c := fun _ ↦ ProjectiveTensor.toOperator 𝕜 F₁ F₂) fun a x _ hx_hom ↦ by
        rw [hom_trivializationAt_baseSet] at hx_hom
        exact bundleDualTensorHom_inCoordinates a x hx_hom.1 hx_hom.2

variable (𝕜 F₁ F₂) in
/-- Fibrewise continuous linear equivalence
`(StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x) ≃L[𝕜] (E₁ x →L[𝕜] E₂ x)` for finite-rank vector bundles. -/
def bundleDualTensorHomEquiv (x : B) : (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x) ≃L[𝕜] (E₁ x →L[𝕜] E₂ x) :=
  have hinv : (bundleDualTensorHom (𝕜 := 𝕜) (E₁ := E₁) (E₂ := E₂) x).IsInvertible := by
    have hx₁ := mem_baseSet_trivializationAt F₁ E₁ x
    have hx₂ := mem_baseSet_trivializationAt F₂ E₂ x
    have hx_tp : x ∈ (trivializationAt PDual TDual x).baseSet := by simpa using ⟨hx₁, hx₂⟩
    have hx_hom : x ∈ (trivializationAt (F₁ →L[𝕜] F₂) LE₁E₂ x).baseSet := by simpa using ⟨hx₁, hx₂⟩
    refine (ContinuousLinearMap.isInvertible_inCoordinates_iff hx_tp hx_hom).1 ?_
    rw [bundleDualTensorHom_inCoordinates x x hx₁ hx₂,
      ← ProjectiveTensor.toOperatorEquiv_toContinuousLinearMap]
    exact ContinuousLinearMap.isInvertible_equiv
  ContinuousLinearEquiv.ofContinuousLinearMap (bundleDualTensorHom x)
    (bundleDualTensorHom x).inverse
    (ContinuousLinearMap.ext fun _ ↦ (hinv.inverse_apply_eq.1 rfl).symm)
    (ContinuousLinearMap.ext fun _ ↦ hinv.inverse_apply_eq.2 rfl)

@[simp] theorem bundleDualTensorHomEquiv_toContinuousLinearMap (x : B) :
    (bundleDualTensorHomEquiv 𝕜 F₁ F₂ (E₁ := E₁) (E₂ := E₂) x).toContinuousLinearMap =
      bundleDualTensorHom (𝕜 := 𝕜) x := (rfl)

@[simp] theorem bundleDualTensorHomEquiv_tmul (x : B) (φ : StrongDual 𝕜 (E₁ x)) (w : E₂ x) :
    bundleDualTensorHomEquiv 𝕜 F₁ F₂ (E₁ := E₁) (E₂ := E₂) x (φ ⊗ₜ[𝕜] w) = φ.smulRight w :=
  bundleDualTensorHom_tmul x φ w

@[simp] theorem bundleDualTensorHomEquiv_symm_smulRight (x : B) (φ : StrongDual 𝕜 (E₁ x))
    (w : E₂ x) :
    (bundleDualTensorHomEquiv 𝕜 F₁ F₂ (E₁ := E₁) (E₂ := E₂) x).symm (φ.smulRight w) = φ ⊗ₜ[𝕜] w :=
  (bundleDualTensorHomEquiv 𝕜 F₁ F₂ x).symm_apply_eq.2 (bundleDualTensorHomEquiv_tmul x φ w).symm

variable (F₁ E₁ F₂ E₂) in
/-- Canonical homeomorphism between the total space of `StrongDual 𝕜 E₁ ⊗ E₂` and the total space
of the Hom bundle `E₁ →L E₂`. -/
def bundleDualTensorHomHomeomorph : TotalSpace PDual TDual ≃ₜ TotalSpace (F₁ →L[𝕜] F₂) LE₁E₂ :=
  have : ∀ x, ContinuousAdd (E₁ x →L[𝕜] E₂ x) := fun _ ↦ inferInstance
  bundleHomeomorph (bundleDualTensorHomEquiv 𝕜 F₁ F₂)
    (continuous_bundleDualTensorHom.congr fun _ ↦ rfl)

@[simp] theorem bundleDualTensorHomHomeomorph_apply (p : TotalSpace PDual TDual) :
    bundleDualTensorHomHomeomorph F₁ E₁ F₂ E₂ p =
      ⟨p.proj, bundleDualTensorHomEquiv 𝕜 F₁ F₂ p.proj p.snd⟩ := by
  have : ∀ x, ContinuousAdd (E₁ x →L[𝕜] E₂ x) := fun _ ↦ inferInstance
  rw [bundleDualTensorHomHomeomorph, bundleHomeomorph_apply]

@[simp] theorem bundleDualTensorHomHomeomorph_symm_apply (p : TotalSpace (F₁ →L[𝕜] F₂) LE₁E₂) :
    (bundleDualTensorHomHomeomorph F₁ E₁ F₂ E₂).symm p =
      ⟨p.proj, (bundleDualTensorHomEquiv 𝕜 F₁ F₂ p.proj).symm p.snd⟩ := by
  have : ∀ x, ContinuousAdd (E₁ x →L[𝕜] E₂ x) := fun _ ↦ inferInstance
  rw [bundleDualTensorHomHomeomorph, bundleHomeomorph_symm_apply]
end DualTensorHomBundle
end BundleOperations
end TauCeti
end
