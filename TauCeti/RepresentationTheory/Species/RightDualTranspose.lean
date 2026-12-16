/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual.Transpose
public import TauCeti.RepresentationTheory.Species.BimoduleDual

/-!
# The reversed arrow at a sink

For a representation `M ⊗[D] X → Y` of a single `(E,D)`-arrow, take the kernel
`K` at the sink. The inclusion of `K` transposes to a map `Mᴿ ⊗[E] K → X` along
`Arrow.rightDual`. Right-linear forms detect a nonzero tensor, so the common
annihilator in `K` is zero. The bimodule and vertex spaces may have arbitrary dimension.

## References

* S. Oppermann, *Auslander-Reiten Theory of Representation-Directed Artinian Rings*,
  Construction 5.6, p. 26.
* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, §1, p. 233. Their right-module convention uses the left
  dual of the opposite bimodule where we use the right dual.
-/

public section

noncomputable section

namespace TauCeti.Species.Arrow

open BalancedTensorProduct

attribute [local instance 100] BalancedTensorProduct.leftModule

variable (M : Arrow) {X Y : Type*} [AddCommGroup X] [Module M.right X]
  [AddCommGroup Y] [Module M.left Y]

/-- The right action bundled with the reflected bimodule. -/
local instance : Module M.leftᵐᵒᵖ M.rightDual.carrier := M.rightDual.rightModule

local instance : SMulCommClass M.right M.leftᵐᵒᵖ M.rightDual.carrier := M.rightDual.commute

local notation "T" => BalancedTensorProduct ℤ M.right M.carrier X

/-- The reflected arrow on the kernel at the sink, valued in the original source. -/
def sinkKernelArrow (f : T →ₗ[M.left] Y) :
    BalancedTensorProduct ℤ M.left M.rightDual.carrier (LinearMap.ker f) →ₗ[M.right] X :=
  rightDualTranspose ℤ M.left M.right M.carrier (LinearMap.ker f).subtype

/-- The reflected arrow is the right-dual transpose of the kernel inclusion. -/
theorem sinkKernelArrow_def (f : T →ₗ[M.left] Y) :
    M.sinkKernelArrow f =
      rightDualTranspose ℤ M.left M.right M.carrier (LinearMap.ker f).subtype := (rfl)

@[simp↓]
theorem sinkKernelArrow_tmul (f : T →ₗ[M.left] Y) (p : M.rightDual.carrier)
    (z : LinearMap.ker f) :
    M.sinkKernelArrow f (tmul ℤ M.left p z) = rightDualHom ℤ M.left M.right M.carrier X z p :=
  rightDualTranspose_tmul ℤ M.left M.right M.carrier (LinearMap.ker f).subtype p z

/-- In the reflected representation the only vector annihilated by the entire
dual bimodule is zero. No surjectivity of the original arrow is required. -/
theorem sinkKernelArrow_eq_zero_iff (f : T →ₗ[M.left] Y)
    (z : LinearMap.ker f) :
    (∀ p : M.rightDual.carrier, M.sinkKernelArrow f (tmul ℤ M.left p z) = 0) ↔ z = 0 := by
  refine ⟨?_, by rintro rfl; simp⟩
  exact (injective_iff_rightDualTranspose ℤ M.left M.right M.carrier
    (LinearMap.ker f).subtype).mp (LinearMap.ker f).subtype_injective z

variable {X' Y' : Type*} [AddCommGroup X'] [Module M.right X']
  [AddCommGroup Y'] [Module M.left Y']

/-- A pair of vertex maps intertwines the reversed arrows exactly when the
kernel map is the restriction of tensoring the original source map. -/
theorem sinkKernelArrow_comm_iff (f : T →ₗ[M.left] Y)
    (g : BalancedTensorProduct ℤ M.right M.carrier X' →ₗ[M.left] Y')
    (a : X →ₗ[M.right] X') (b : LinearMap.ker f →ₗ[M.left] LinearMap.ker g) :
    (∀ t, a (M.sinkKernelArrow f t) = M.sinkKernelArrow g (lTensor ℤ M.rightDual.carrier b t)) ↔
      ∀ z : LinearMap.ker f, lTensor ℤ M.carrier a z = (b z).val := by
  exact (rightDualTranspose_comm_iff ℤ M.left M.right M.carrier
    (LinearMap.ker f).subtype (LinearMap.ker g).subtype a b).symm

/-- A source map whose tensor sends the first kernel into the second extends
uniquely to a morphism of reversed arrows. The hypothesis holds in particular
for the source component of a morphism of the original representations. -/
theorem existsUnique_sinkKernelArrow_comm (f : T →ₗ[M.left] Y)
    (g : BalancedTensorProduct ℤ M.right M.carrier X' →ₗ[M.left] Y')
    (a : X →ₗ[M.right] X') (h : ∀ t, f t = 0 → g (lTensor ℤ M.carrier a t) = 0) :
    ∃! b : LinearMap.ker f →ₗ[M.left] LinearMap.ker g,
      ∀ t, a (M.sinkKernelArrow f t) = M.sinkKernelArrow g (lTensor ℤ M.rightDual.carrier b t) := by
  let tensorMap : T →ₗ[M.left] BalancedTensorProduct ℤ M.right M.carrier X' :=
    { __ := (lTensor ℤ M.carrier a).toAddHom
      map_smul' := fun e t ↦ by
        rw [lTensor_eq_map]
        exact map_smul_left M.left LinearMap.id (a.restrictScalars ℤ)
          (fun _ _ ↦ rfl) a.map_smul (fun _ _ ↦ rfl) e t }
  let b : LinearMap.ker f →ₗ[M.left] LinearMap.ker g := tensorMap.restrict h
  refine ⟨b, (M.sinkKernelArrow_comm_iff f g a b).mpr (fun _ ↦ rfl), ?_⟩
  intro c hc
  exact LinearMap.ext fun z ↦ Subtype.ext ((M.sinkKernelArrow_comm_iff f g a c).mp hc z).symm

end TauCeti.Species.Arrow
