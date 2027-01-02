/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TensorProduct.LieModule
public import TauCeti.RepresentationTheory.GKModule.Tensor.Basic
public import TauCeti.RepresentationTheory.GKModule.Trivial
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Tensoring a `(𝔤, K)`-module with a trivial factor

Tensoring with a fixed vector of a trivial module gives the morphism
`TauCeti.GKModule.Hom.tmulRight`. This morphism is injective when the vector is nonzero,
even for infinite-dimensional factors.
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

variable {U : Type*} [AddCommGroup U] [Module k U]

local notation "T" => TrivialLieModule k L U

/-- Tensor with a fixed vector in the trivial factor. -/
def Hom.tmulRight (u : T) : M.Hom (M.tensor (GKModule.trivial Ad U)) where
  toLinearMap := (TensorProduct.mk k V T).flip u
  map_lie' := by
    intro X v
    simp only [LinearMap.toFun_eq_coe, LinearMap.flip_apply, TensorProduct.mk_apply,
      lie_tmul_of_isTrivial_right]
  map_ρ a v := by
    -- The inherited Lie module map sends a vector w to w ⊗ u by TensorProduct.mk.
    exact ((tensor_ρ_apply_tmul M (GKModule.trivial Ad U) a v u).trans
      (congrArg (fun t ↦ M.ρ a v ⊗ₜ[k] t) (trivial_ρ_apply U a u))).symm

@[simp]
theorem Hom.tmulRight_apply (u : T) (v : V) : tmulRight M u v = v ⊗ₜ[k] u := (rfl)

theorem Hom.tmulRight_injective {u : T} (hu : u ≠ 0) :
    Function.Injective (tmulRight M u) := by
  apply (injective_iff_map_eq_zero (tmulRight M u).toLieModuleHom.toLinearMap).2
  intro v hv
  rw [LieModuleHom.coe_toLinearMap, coe_toLieModuleHom, tmulRight_apply] at hv
  exact by_contra fun hn ↦ tmul_ne_zero (R := k) hn hu hv

end TauCeti.GKModule
