/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.RepresentationTheory.GKModule.Hom

/-!
# Tensoring a `(𝔤, K)`-module with a trivial factor

A tensor product of the factors at infinity with the finite part of an automorphic
representation carries a `(𝔤, K)`-action through its first factor. The finite part can be
infinite-dimensional. For a pure tensor the K-orbit is contained in the image of the
finite-dimensional span of the orbit of its first component.

* `TauCeti.GKModule.tensorTrivial` puts these actions on the tensor product.
* `TauCeti.GKModule.Hom.tensorTrivial` tensors a morphism with a linear map on the
  second factor and respects identities and composition.
-/

public section

noncomputable section

open scoped TensorProduct
open TensorProduct.LieModule

namespace TauCeti.GKModule

variable {k L K V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Monoid K]
  {Ad : Representation k K L} [Representation.IsLieAction Ad]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  (M : GKModule Ad V)

variable (U : Type*) [AddCommGroup U] [Module k U]

local notation "T" => TrivialLieModule k L U

/-- Both the Lie algebra and the monoid act through the first factor. -/
def tensorTrivial : GKModule Ad (V ⊗[k] T) where
  ρ := M.ρ.tprod (Representation.trivial k K T)
  map_lie a X x := by
    induction x using TensorProduct.inductionOn with
    | tmul v u =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, lie_tmul_right,
        trivial_lie_zero, TensorProduct.tmul_zero, add_zero, M.map_lie]
    | add x y hx hy => rw [lie_add, map_add, hx, hy, map_add, lie_add]
  isGFinite x := by
    induction x using TensorProduct.inductionOn with
    | tmul v u =>
      let i : M.ρ.IntertwiningMap (M.ρ.tprod (Representation.trivial k K T)) :=
        { toLinearMap := (TensorProduct.mk k V T).flip u
          isIntertwining' := fun a ↦ by
            refine LinearMap.ext fun w ↦ ?_
            simp [Representation.tprod_apply] }
      exact Representation.IsGFinite.map i (M.isGFinite v)
    | add x y hx hy => exact hx.add hy

theorem tensorTrivial_ρ :
    (M.tensorTrivial U).ρ = M.ρ.tprod (Representation.trivial k K T) := (rfl)

variable {U}

@[simp]
theorem tensorTrivial_tmul (a : K) (v : V) (u : T) :
    (tensorTrivial M U).ρ a (v ⊗ₜ[k] u) = M.ρ a v ⊗ₜ[k] u := by
  rw [tensorTrivial_ρ, Representation.tprod_apply, TensorProduct.map_tmul,
    Representation.trivial_apply]

variable {M}
  {V' : Type*} [AddCommGroup V'] [Module k V'] [LieRingModule L V'] [LieModule k L V']
  {N : GKModule Ad V'} {U' : Type*} [AddCommGroup U'] [Module k U']

local notation "T'" => TrivialLieModule k L U'

/-- Tensor a morphism with a linear map on the trivial factor. -/
def Hom.tensorTrivial (q : M.Hom N) (f : U →ₗ[k] U') :
    (M.tensorTrivial U).Hom (N.tensorTrivial U') where
  toLieModuleHom := TensorProduct.LieModule.map q.toLieModuleHom
    { toLinearMap := (show T →ₗ[k] T' from f)
      map_lie' := by simp [trivial_lie_zero] }
  map_ρ a x := by
    let h : (Representation.trivial k K T).IntertwiningMap (Representation.trivial k K T') :=
      ⟨f, fun _ ↦ rfl⟩
    have e := (q.toIntertwiningMap.tensor h).isIntertwining' a
    have hq : q.toIntertwiningMap.toLinearMap = q.toLieModuleHom.toLinearMap :=
      LinearMap.ext fun v ↦ congrFun q.coe_toIntertwiningMap v
    rw [Representation.IntertwiningMap.toLinearMap_tensor, hq] at e
    -- Both tensor products use the same underlying linear map.
    exact LinearMap.congr_fun e x

@[simp]
theorem Hom.tensorTrivial_tmul (q : M.Hom N) (f : U →ₗ[k] U') (v : V) (u : T) :
    q.tensorTrivial f (v ⊗ₜ[k] u) =
      q v ⊗ₜ[k] (TrivialLieModule.equiv k L U').symm (f (TrivialLieModule.equiv k L U u)) :=
  (rfl)

theorem Hom.toLinearMap_tensorTrivial (q : M.Hom N) (f : U →ₗ[k] U') :
    (q.tensorTrivial f).toLieModuleHom.toLinearMap =
      TensorProduct.map q.toLieModuleHom.toLinearMap (show T →ₗ[k] T' from f) := by
  rfl

theorem Hom.tensorTrivial_bijective {q : M.Hom N} (hq : Function.Bijective q)
    {f : U →ₗ[k] U'} (hf : Function.Bijective f) : Function.Bijective (q.tensorTrivial f) := by
  rw [← Hom.coe_toLieModuleHom, ← LieModuleHom.coe_toLinearMap, Hom.toLinearMap_tensorTrivial]
  exact TensorProduct.map_bijective hq hf

/-- Tensoring the two identity maps gives the identity morphism. -/
@[simp]
theorem Hom.id_tensorTrivial (M : GKModule Ad V) (U : Type*) [AddCommGroup U] [Module k U] :
    (Hom.id M).tensorTrivial (LinearMap.id : U →ₗ[k] U) = Hom.id (M.tensorTrivial U) := by
  refine Hom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul v u =>
    rw [tensorTrivial_tmul, id_apply, id_apply, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
  {P : GKModule Ad W} {U'' : Type*} [AddCommGroup U''] [Module k U'']

/-- A composite on the tensor products is given by the composites on both factors. -/
theorem Hom.tensorTrivial_comp (q : M.Hom N) (r : N.Hom P) (f : U →ₗ[k] U')
    (g : U' →ₗ[k] U'') :
    (r.tensorTrivial g).comp (q.tensorTrivial f) = (r.comp q).tensorTrivial (g.comp f) := by
  refine Hom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul v u =>
    rw [comp_apply, tensorTrivial_tmul, tensorTrivial_tmul, tensorTrivial_tmul,
      comp_apply, LinearMap.comp_apply, LinearEquiv.apply_symm_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end TauCeti.GKModule
