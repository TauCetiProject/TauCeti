/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Tensor.Basic
public import TauCeti.RepresentationTheory.GKModule.Trivial
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Equivalence
public import TauCeti.RepresentationTheory.Intertwining.Transport

/-!
# Tensoring a `(𝔤, K)`-module with a representation of another group

The algebraic tensor product of a module at infinity and a representation
at the finite places has a natural joint action. The second factor has
trivial Lie and compact actions. No finite-dimensionality is imposed on
either factor.

For an automorphic representation the second factor is the restricted
tensor product of the finite local representations. The additional monoid
acts by the identity on the first factor and its given representation on
the second.

Isomorphic factors have equivalent tensor products
(`TauCeti.GKModule.isEquivalent_externalTensor`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.GKModule

variable {k L K D V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Monoid K]
  {Ad : Representation k K L} [Representation.IsLieAction Ad]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  (M : GKModule Ad V)

variable {U : Type*} [AddCommGroup U] [Module k U]

local notation "T" => TrivialLieModule k L U

section Monoid

variable [Monoid D] (σ : Representation k D U)

private theorem trivial_tprod_eq_tensor (g : D) :
    ((Representation.trivial k D V).tprod (σ.transport (TrivialLieModule.equiv k L U).symm)) g =
      ((Hom.id M).tensor (Hom.trivial Ad (σ g))).toLieModuleHom.toLinearMap := by
  rw [Representation.tprod_apply, Hom.toLinearMap_tensor]
  refine TensorProduct.ext' fun v u ↦ ?_
  simp [Hom.toLinearMap_trivial]

/-- The second monoid acts on the second tensor factor. Its action commutes with
both actions on the first factor. -/
def externalTensor : CommutingAction (M.tensor (GKModule.trivial Ad U)) D where
  ρ := (Representation.trivial k D V).tprod (σ.transport (TrivialLieModule.equiv k L U).symm)
  map_lie g X x := by
    rw [trivial_tprod_eq_tensor M σ, LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom,
      Hom.map_lie]
  map_ρ g a x := by
    rw [trivial_tprod_eq_tensor M σ, LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom,
      Hom.map_ρ_apply]

/-- The underlying action of the second monoid is its tensor product with the trivial action. -/
theorem externalTensor_ρ :
    (M.externalTensor σ).ρ =
      (Representation.trivial k D V).tprod (σ.transport (TrivialLieModule.equiv k L U).symm) :=
  (rfl)

/-- The action of each element is the identity tensored with its action on the second factor. -/
theorem externalTensor_ρ_apply (g : D) :
    (M.externalTensor σ).ρ g =
      ((Hom.id M).tensor (Hom.trivial Ad (σ g))).toLieModuleHom.toLinearMap :=
  trivial_tprod_eq_tensor M σ g

@[simp]
theorem externalTensor_ρ_apply_tmul (g : D) (v : V) (u : T) :
    (M.externalTensor σ).ρ g (v ⊗ₜ[k] u) =
      v ⊗ₜ[k] (TrivialLieModule.equiv k L U).symm (σ g (TrivialLieModule.equiv k L U u)) := by
  simp only [externalTensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul,
    Representation.trivial_apply, Representation.transport_apply, LinearEquiv.symm_symm]

/-- Restriction along a monoid homomorphism changes only the second factor. -/
@[simp]
theorem externalTensor_comp {D' : Type*} [Monoid D'] (φ : D' →* D) :
    (M.externalTensor σ).comp φ = M.externalTensor (σ.comp φ) := by
  apply CommutingAction.ext
  rw [CommutingAction.comp_ρ]
  refine MonoidHom.ext fun g ↦ ?_
  rw [MonoidHom.comp_apply, externalTensor_ρ_apply, externalTensor_ρ_apply, MonoidHom.comp_apply]

end Monoid

instance instIsSmoothExternalTensor [Group D] [TopologicalSpace D]
    (σ : Representation k D U) [σ.IsSmooth] :
    (M.externalTensor σ).ρ.IsSmooth := by
  rw [externalTensor_ρ]
  have := (σ.transportEquiv (TrivialLieModule.equiv k L U).symm).isSmooth_iff.mp ‹σ.IsSmooth›
  exact Representation.IsSmooth.trivial_tprod _

variable {M} in
/-- If `D` acts smoothly on the external tensor product and the first factor is nonzero,
then `σ` is smooth. -/
theorem isSmooth_right_of_externalTensor [Group D] [TopologicalSpace D]
    {σ : Representation k D U} [Nontrivial V] [(M.externalTensor σ).ρ.IsSmooth] :
    σ.IsSmooth := by
  have hs := ‹(M.externalTensor σ).ρ.IsSmooth›
  rw [externalTensor_ρ] at hs
  exact (σ.transportEquiv (TrivialLieModule.equiv k L U).symm).isSmooth_iff.mpr
    (Representation.IsSmooth.of_trivial_tprod (M := V))

variable {M}
  {V' : Type*} [AddCommGroup V'] [Module k V'] [LieRingModule L V'] [LieModule k L V']
  {N : GKModule Ad V'} {U' : Type*} [AddCommGroup U'] [Module k U']

/-- Tensoring a `(𝔤, K)`-map with a `D`-intertwiner gives a `D`-equivariant `(𝔤, K)`-map. -/
theorem Hom.isIntertwiningMap_externalTensor [Monoid D] (q : M.Hom N)
    {σ : Representation k D U} {τ : Representation k D U'} (f : σ.IntertwiningMap τ) :
    (M.externalTensor σ).ρ.IsIntertwiningMap (N.externalTensor τ).ρ
      (q.tensor (Hom.trivial Ad f.toLinearMap)).toLieModuleHom.toLinearMap := by
  rw [Hom.toLinearMap_tensor, Hom.toLinearMap_trivial, externalTensor_ρ, externalTensor_ρ]
  let h : (Representation.trivial k D V).IntertwiningMap (Representation.trivial k D V') :=
    ⟨q.toLieModuleHom.toLinearMap, fun _ ↦ by ext v; simp⟩
  let l := (σ.transportEquiv (TrivialLieModule.equiv k L U).symm).symm.toIntertwiningMap
  let r := (τ.transportEquiv (TrivialLieModule.equiv k L U').symm).toIntertwiningMap
  have he : (r.comp (f.comp l)).toLinearMap =
      (TrivialLieModule.equiv k L U').symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ
        (TrivialLieModule.equiv k L U).toLinearMap := by
    ext u
    simp [l, r]
  rw [← he, ← show h.toLinearMap = q.toLieModuleHom.toLinearMap from rfl,
    ← Representation.IntertwiningMap.toLinearMap_tensor]
  exact ⟨(h.tensor (r.comp (f.comp l))).isIntertwining⟩

/-- Isomorphic factors have equivalent external tensor products. -/
theorem isEquivalent_externalTensor [Monoid D] {σ : Representation k D U}
    {τ : Representation k D U'} (q : M.Hom N) (hq : Function.Bijective q) (e : σ.Equiv τ) :
    (M.externalTensor σ).IsEquivalent (N.externalTensor τ) :=
  CommutingAction.isEquivalent_iff.2 ⟨q.tensor (Hom.trivial Ad e.toLinearMap),
    q.isIntertwiningMap_externalTensor e.toIntertwiningMap,
    Hom.tensor_bijective hq (Hom.trivial_bijective e.toLinearEquiv.bijective)⟩

end TauCeti.GKModule
