/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import TauCeti.RepresentationTheory.GKModule.Hom

/-!
# Trivial (𝔤, K)-modules

Every vector space defines a (𝔤, K)-module with zero Lie action and trivial K-action.
A linear map gives a morphism of these modules. This construction preserves
identities, composition and bijectivity.
-/

public section

noncomputable section

namespace TauCeti.GKModule

variable {k L K : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Monoid K]
  {Ad : Representation k K L} [Representation.IsLieAction Ad]
  (U : Type*) [AddCommGroup U] [Module k U]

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

@[simp]
theorem trivial_ρ_apply (a : K) (u : T) : (trivial Ad U).ρ a u = u := by
  rw [trivial_ρ, Representation.trivial_apply]

instance : (trivial Ad U).ρ.IsTrivial := by
  rw [trivial_ρ]
  infer_instance

variable {U} {U' : Type*} [AddCommGroup U'] [Module k U']

local notation "T'" => TrivialLieModule k L U'

variable (Ad) in
/-- Regard a linear map as a morphism of trivial (𝔤, K)-modules. -/
def Hom.trivial (f : U →ₗ[k] U') : (trivial Ad U).Hom (trivial Ad U') where
  toLinearMap := (TrivialLieModule.equiv k L U').symm.toLinearMap ∘ₗ f ∘ₗ
    (TrivialLieModule.equiv k L U).toLinearMap
  map_lie' := by simp [trivial_lie_zero]
  map_ρ a u := by
    rw [trivial_ρ_apply, trivial_ρ_apply]

@[simp]
theorem Hom.trivial_apply (f : U →ₗ[k] U') (u : T) :
    Hom.trivial Ad f u =
      (TrivialLieModule.equiv k L U').symm (f (TrivialLieModule.equiv k L U u)) := (rfl)

theorem Hom.toLinearMap_trivial (f : U →ₗ[k] U') :
    (Hom.trivial Ad f).toLieModuleHom.toLinearMap =
      (TrivialLieModule.equiv k L U').symm.toLinearMap ∘ₗ f ∘ₗ
        (TrivialLieModule.equiv k L U).toLinearMap := (rfl)

@[simp]
theorem Hom.trivial_id :
    Hom.trivial Ad (LinearMap.id : U →ₗ[k] U) = Hom.id (GKModule.trivial Ad U) := by
  ext u
  rw [trivial_apply, LinearMap.id_apply, LinearEquiv.symm_apply_apply, id_apply]

theorem Hom.trivial_comp {U'' : Type*} [AddCommGroup U''] [Module k U''] (f : U →ₗ[k] U')
    (g : U' →ₗ[k] U'') :
    (Hom.trivial Ad g).comp (Hom.trivial Ad f) = Hom.trivial Ad (g.comp f) := by
  ext u
  rw [comp_apply, trivial_apply, trivial_apply, trivial_apply, LinearEquiv.apply_symm_apply,
    LinearMap.comp_apply]

theorem Hom.trivial_bijective {f : U →ₗ[k] U'} (hf : Function.Bijective f) :
    Function.Bijective (Hom.trivial Ad f) := by
  rw [show ⇑(Hom.trivial Ad f) = (TrivialLieModule.equiv k L U').symm ∘ f ∘
    TrivialLieModule.equiv k L U from funext (Hom.trivial_apply f)]
  exact (TrivialLieModule.equiv k L U').symm.bijective.comp
    (hf.comp (TrivialLieModule.equiv k L U).bijective)

end TauCeti.GKModule
