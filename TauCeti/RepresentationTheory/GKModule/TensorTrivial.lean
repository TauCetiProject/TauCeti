/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TensorProduct.LieModule
public import TauCeti.RepresentationTheory.GKModule.Tensor
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Tensoring a `(𝔤, K)`-module with a trivial factor

A tensor product of the factors at infinity with the finite part of an automorphic
representation carries a `(𝔤, K)`-action through its first factor. The finite part can be
infinite-dimensional. The diagonal tensor product specializes to this case
by making both actions on the second factor trivial.

* `TauCeti.GKModule.tensorTrivial` puts these actions on the tensor product.
* `TauCeti.GKModule.Hom.tensorTrivial` tensors a morphism with a linear map on the
  second factor and respects identities and composition.
* `TauCeti.GKModule.Hom.tmulRight` tensors vectors with a fixed vector.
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

variable (Ad) in
/-- The (𝔤, K)-module with both actions trivial. -/
def trivial : GKModule Ad T where
  ρ := Representation.trivial k K T
  map_lie a X u := by simp only [trivial_lie_zero, map_zero]
  isGFinite u := by
    apply Representation.IsGFinite.of_forall_apply_mem (W := Submodule.span k {u})
    intro a
    rw [Representation.trivial_apply]
    exact Submodule.subset_span (Set.mem_singleton u)

theorem trivial_ρ : (trivial Ad U).ρ = Representation.trivial k K T := (rfl)

/-- Both the Lie algebra and the monoid act through the first factor. -/
def tensorTrivial : GKModule Ad (V ⊗[k] T) := M.tensor (trivial Ad U)

theorem tensorTrivial_ρ :
    (M.tensorTrivial U).ρ = M.ρ.tprod (Representation.trivial k K T) := by
  rw [tensorTrivial, tensor_ρ, trivial_ρ]

variable {U}

@[simp]
theorem tensorTrivial_ρ_apply_tmul (a : K) (v : V) (u : T) :
    (tensorTrivial M U).ρ a (v ⊗ₜ[k] u) = M.ρ a v ⊗ₜ[k] u := by
  rw [tensorTrivial, tensor_ρ_apply_tmul, trivial_ρ, Representation.trivial_apply]

/-- Tensor with a fixed vector in the trivial factor. -/
def Hom.tmulRight (u : T) : M.Hom (M.tensorTrivial U) where
  toLinearMap := (TensorProduct.mk k V T).flip u
  map_lie' := by
    intro X v
    simp only [LinearMap.toFun_eq_coe, LinearMap.flip_apply, TensorProduct.mk_apply,
      lie_tmul_of_isTrivial_right]
  map_ρ a v := (tensorTrivial_ρ_apply_tmul M a v u).symm

@[simp]
theorem Hom.tmulRight_apply (u : T) (v : V) : tmulRight M u v = v ⊗ₜ[k] u := (rfl)

theorem Hom.tmulRight_injective {u : T} (hu : u ≠ 0) :
    Function.Injective (tmulRight M u) := by
  apply (injective_iff_map_eq_zero (tmulRight M u).toLieModuleHom.toLinearMap).2
  intro v hv
  rw [LieModuleHom.coe_toLinearMap, coe_toLieModuleHom, tmulRight_apply] at hv
  exact by_contra fun hn ↦ tmul_ne_zero (R := k) hn hu hv

variable {M}
  {V' : Type*} [AddCommGroup V'] [Module k V'] [LieRingModule L V'] [LieModule k L V']
  {N : GKModule Ad V'} {U' : Type*} [AddCommGroup U'] [Module k U']

local notation "T'" => TrivialLieModule k L U'

variable (Ad) in
/-- Regard a linear map as a morphism of trivial (𝔤, K)-modules. -/
def Hom.trivial (f : U →ₗ[k] U') : (trivial Ad U).Hom (trivial Ad U') where
  toLinearMap := (TrivialLieModule.equiv k L U').symm.toLinearMap ∘ₗ f ∘ₗ
    (TrivialLieModule.equiv k L U).toLinearMap
  map_lie' := by simp [trivial_lie_zero]
  map_ρ a u := by
    rw [trivial_ρ, trivial_ρ, Representation.trivial_apply, Representation.trivial_apply]

@[simp]
theorem Hom.trivial_apply (f : U →ₗ[k] U') (u : T) :
    Hom.trivial Ad f u =
      (TrivialLieModule.equiv k L U').symm (f (TrivialLieModule.equiv k L U u)) := (rfl)

/-- Tensor a morphism with a linear map on the trivial factor. -/
def Hom.tensorTrivial (q : M.Hom N) (f : U →ₗ[k] U') :
    (M.tensorTrivial U).Hom (N.tensorTrivial U') :=
  q.tensor (Hom.trivial Ad f)

@[simp]
theorem Hom.tensorTrivial_tmul (q : M.Hom N) (f : U →ₗ[k] U') (v : V) (u : T) :
    q.tensorTrivial f (v ⊗ₜ[k] u) =
      q v ⊗ₜ[k] (TrivialLieModule.equiv k L U').symm (f (TrivialLieModule.equiv k L U u)) := by
  have h := q.tensor_tmul (Hom.trivial Ad f) v u
  rw [Hom.trivial_apply] at h
  exact h

theorem Hom.toLinearMap_tensorTrivial (q : M.Hom N) (f : U →ₗ[k] U') :
    (q.tensorTrivial f).toLieModuleHom.toLinearMap = TensorProduct.map q.toLieModuleHom.toLinearMap
      ((TrivialLieModule.equiv k L U').symm.toLinearMap ∘ₗ f ∘ₗ
        (TrivialLieModule.equiv k L U).toLinearMap) :=
  q.toLinearMap_tensor (Hom.trivial Ad f)

theorem Hom.tensorTrivial_bijective {q : M.Hom N} (hq : Function.Bijective q)
    {f : U →ₗ[k] U'} (hf : Function.Bijective f) : Function.Bijective (q.tensorTrivial f) := by
  apply Hom.tensor_bijective hq
  exact (TrivialLieModule.equiv k L U').symm.bijective.comp
    (hf.comp (TrivialLieModule.equiv k L U).bijective)

@[simp]
theorem Hom.tensorTrivial_id (M : GKModule Ad V) (U : Type*) [AddCommGroup U] [Module k U] :
    (Hom.id M).tensorTrivial (LinearMap.id : U →ₗ[k] U) = Hom.id (M.tensorTrivial U) := by
  have h : Hom.trivial Ad (LinearMap.id : U →ₗ[k] U) = Hom.id (GKModule.trivial Ad U) := by
    ext u
    rw [trivial_apply, LinearMap.id_apply, LinearEquiv.symm_apply_apply, id_apply]
  simp only [Hom.tensorTrivial, GKModule.tensorTrivial, h, tensor_id]

variable {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
  {P : GKModule Ad W} {U'' : Type*} [AddCommGroup U''] [Module k U'']

theorem Hom.tensorTrivial_comp (q : M.Hom N) (r : N.Hom P) (f : U →ₗ[k] U')
    (g : U' →ₗ[k] U'') :
    (r.tensorTrivial g).comp (q.tensorTrivial f) = (r.comp q).tensorTrivial (g.comp f) := by
  have h : (Hom.trivial Ad g).comp (Hom.trivial Ad f) = Hom.trivial Ad (g.comp f) := by
    ext u
    rw [comp_apply, trivial_apply, trivial_apply, trivial_apply, LinearEquiv.apply_symm_apply,
      LinearMap.comp_apply]
  simp only [Hom.tensorTrivial, GKModule.tensorTrivial, tensor_comp, h]

end TauCeti.GKModule
