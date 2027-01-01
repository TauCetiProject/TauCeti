/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.RepresentationTheory.GKModule.Hom
import TauCeti.RepresentationTheory.Tensor.GFinite

/-!
# Tensor products of (𝔤, K)-modules

The tensor product carries the diagonal K-action and the usual sum of the
two Lie algebra actions. Tensoring morphisms preserves identities and
composition. In particular an isomorphism on each factor induces one on
the tensor product.
-/

public section

noncomputable section

open scoped TensorProduct
open TensorProduct.LieModule

namespace TauCeti.GKModule

variable {k L K : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Monoid K]
  {Ad : Representation k K L} [Ad.IsLieAction]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
  (M : GKModule Ad V) (N : GKModule Ad W)

/-- The diagonal tensor product of two (𝔤, K)-modules. -/
def tensor : GKModule Ad (V ⊗[k] W) where
  ρ := M.ρ.tprod N.ρ
  map_lie a X x := by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, lie_tmul_right,
        map_add, M.map_lie, N.map_lie]
    | add x y hx hy => rw [lie_add, map_add, hx, hy, map_add, lie_add]
  isGFinite x := by
    induction x using TensorProduct.inductionOn with
    | tmul v w => exact (M.isGFinite v).tmul (N.isGFinite w)
    | add x y hx hy => exact hx.add hy

theorem tensor_ρ : (M.tensor N).ρ = M.ρ.tprod N.ρ := (rfl)

@[simp]
theorem tensor_ρ_apply_tmul (a : K) (v : V) (w : W) :
    (M.tensor N).ρ a (v ⊗ₜ[k] w) = M.ρ a v ⊗ₜ[k] N.ρ a w := by
  rw [tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]

variable {M N}
  {V' : Type*} [AddCommGroup V'] [Module k V'] [LieRingModule L V'] [LieModule k L V']
  {W' : Type*} [AddCommGroup W'] [Module k W'] [LieRingModule L W'] [LieModule k L W']
  {M' : GKModule Ad V'} {N' : GKModule Ad W'}

/-- Tensor a pair of morphisms of (𝔤, K)-modules. -/
def Hom.tensor (q : M.Hom M') (r : N.Hom N') : (M.tensor N).Hom (M'.tensor N') where
  toLieModuleHom := TensorProduct.LieModule.map q.toLieModuleHom r.toLieModuleHom
  map_ρ a x := by
    have he : (q.toIntertwiningMap.tensor r.toIntertwiningMap).toLinearMap =
        TensorProduct.map q.toLieModuleHom.toLinearMap r.toLieModuleHom.toLinearMap := by
      rw [Representation.IntertwiningMap.toLinearMap_tensor]
      congr 1 <;> ext y <;> simp only [Representation.IntertwiningMap.coe_toLinearMap,
        Hom.coe_toIntertwiningMap, LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom]
    rw [tensor_ρ, tensor_ρ, ← LieModuleHom.coe_toLinearMap, TensorProduct.LieModule.toLinearMap_map,
      ← he, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.isIntertwining]

@[simp]
theorem Hom.tensor_tmul (q : M.Hom M') (r : N.Hom N') (v : V) (w : W) :
    q.tensor r (v ⊗ₜ[k] w) = q v ⊗ₜ[k] r w :=
  TensorProduct.LieModule.map_tmul _ _ _ _

theorem Hom.toLinearMap_tensor (q : M.Hom M') (r : N.Hom N') :
    (q.tensor r).toLieModuleHom.toLinearMap =
      TensorProduct.map q.toLieModuleHom.toLinearMap r.toLieModuleHom.toLinearMap := (rfl)

theorem Hom.tensor_bijective {q : M.Hom M'} {r : N.Hom N'} (hq : Function.Bijective q)
    (hr : Function.Bijective r) : Function.Bijective (q.tensor r) := by
  rw [← Hom.coe_toLieModuleHom, ← LieModuleHom.coe_toLinearMap, Hom.toLinearMap_tensor]
  rw [← Hom.coe_toLieModuleHom, ← LieModuleHom.coe_toLinearMap] at hq hr
  exact TensorProduct.map_bijective hq hr

/-- Morphisms out of a tensor product agree if they agree on pure tensors. -/
@[ext]
theorem Hom.tensor_ext {φ ψ : (M.tensor N).Hom M'}
    (h : ∀ v w, φ (v ⊗ₜ[k] w) = ψ (v ⊗ₜ[k] w)) : φ = ψ := by
  have e : φ.toLieModuleHom.toLinearMap = ψ.toLieModuleHom.toLinearMap := by
    apply TensorProduct.ext'
    simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom]
    exact h
  refine Hom.ext fun x ↦ ?_
  rw [← Hom.coe_toLieModuleHom, ← Hom.coe_toLieModuleHom ψ, ← LieModuleHom.coe_toLinearMap,
    e, LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom]

@[simp]
theorem Hom.tensor_id (M : GKModule Ad V) (N : GKModule Ad W) :
    (Hom.id M).tensor (Hom.id N) = Hom.id (M.tensor N) := by
  refine Hom.tensor_ext fun v w ↦ ?_
  rw [tensor_tmul, id_apply, id_apply, id_apply]

variable {V'' : Type*} [AddCommGroup V''] [Module k V''] [LieRingModule L V''] [LieModule k L V'']
  {W'' : Type*} [AddCommGroup W''] [Module k W''] [LieRingModule L W''] [LieModule k L W'']
  {M'' : GKModule Ad V''} {N'' : GKModule Ad W''}

theorem Hom.tensor_comp (q : M.Hom M') (q' : M'.Hom M'') (r : N.Hom N') (r' : N'.Hom N'') :
    (q'.tensor r').comp (q.tensor r) = (q'.comp q).tensor (r'.comp r) := by
  refine Hom.tensor_ext fun v w ↦ ?_
  rw [comp_apply, tensor_tmul, tensor_tmul, tensor_tmul, comp_apply, comp_apply]

end TauCeti.GKModule
