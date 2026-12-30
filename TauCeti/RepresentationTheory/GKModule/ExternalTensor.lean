/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Tensor.Basic
public import TauCeti.RepresentationTheory.GKModule.Trivial
public import TauCeti.RepresentationTheory.GKModule.CommutingAction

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

-- TrivialLieModule changes the Lie action, leaving the vector space unchanged.
-- The equiv used by Hom.trivial is the identity on the underlying vector space.
private theorem trivial_tprod_eq_tensor (g : D) :
    ((Representation.trivial k D V).tprod (show Representation k D T from σ)) g =
      ((Hom.id M).tensor (Hom.trivial Ad (σ g))).toLieModuleHom.toLinearMap := by
  rw [Representation.tprod_apply, Hom.toLinearMap_tensor, Hom.toLinearMap_trivial]
  congr 1
  ext v
  simp

/-- The second monoid acts on the second tensor factor. Its action commutes with
both actions on the first factor. -/
def externalTensor : CommutingAction (M.tensor (GKModule.trivial Ad U)) D where
  ρ := (Representation.trivial k D V).tprod (show Representation k D T from σ)
  map_lie g X x := by
    rw [trivial_tprod_eq_tensor M σ, LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom,
      Hom.map_lie]
  map_ρ g a x := by
    rw [trivial_tprod_eq_tensor M σ, LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom,
      Hom.map_ρ_apply]

/-- The underlying action of the second monoid is its tensor product with the trivial action. -/
theorem externalTensor_ρ :
    (M.externalTensor σ).ρ =
      (Representation.trivial k D V).tprod (show Representation k D T from σ) := (rfl)

/-- The action of each element is the identity tensored with its action on the second factor. -/
theorem externalTensor_ρ_apply (g : D) :
    (M.externalTensor σ).ρ g =
      ((Hom.id M).tensor (Hom.trivial Ad (σ g))).toLieModuleHom.toLinearMap :=
  trivial_tprod_eq_tensor M σ g

@[simp]
theorem externalTensor_ρ_apply_tmul (g : D) (v : V) (u : T) :
    (M.externalTensor σ).ρ g (v ⊗ₜ[k] u) = v ⊗ₜ[k] (show T from σ g u) := by
  rw [externalTensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul,
    Representation.trivial_apply]
  -- Viewing σ on the type synonym T leaves its action on vectors unchanged.
  rfl

end Monoid

instance instIsSmoothExternalTensor [Group D] [TopologicalSpace D]
    (σ : Representation k D U) [σ.IsSmooth] :
    (M.externalTensor σ).ρ.IsSmooth := by
  -- Representation.instIsSmoothTprod requires separate continuity of multiplication.
  -- Coordinates on the trivial first factor give a direct sum of copies of σ.
  classical
  let τ : Representation k D T := σ
  have : τ.IsSmooth := ‹σ.IsSmooth›
  let b := Module.Free.chooseBasis k V
  let ι := Module.Free.ChooseBasisIndex k V
  let e := TensorProduct.congr b.repr (LinearEquiv.refl k T) ≪≫ₗ
    TensorProduct.finsuppScalarLeft k T ι ≪≫ₗ finsuppLEquivDirectSum k T ι
  let q : (M.externalTensor σ).ρ.IntertwiningMap (Representation.directSum fun _ : ι ↦ τ) :=
    { toLinearMap := e.toLinearMap
      isIntertwining' g := by
        refine TensorProduct.ext' fun v u ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, externalTensor_ρ_apply_tmul]
        -- Both τ and σ act by the same linear maps on the underlying vector space of T.
        change e (v ⊗ₜ[k] τ g u) = (Representation.directSum fun _ : ι ↦ τ) g (e (v ⊗ₜ[k] u))
        ext i
        simp [e, Representation.directSum_apply, DirectSum.lmap_apply] }
  exact Representation.IsSmooth.of_injective q e.injective

variable {M}
  {V' : Type*} [AddCommGroup V'] [Module k V'] [LieRingModule L V'] [LieModule k L V']
  {N : GKModule Ad V'} {U' : Type*} [AddCommGroup U'] [Module k U']

/-- Tensoring a `(𝔤, K)`-map with a `D`-intertwiner gives a `D`-equivariant `(𝔤, K)`-map. -/
theorem Hom.externalTensor_intertwines [Monoid D] (q : M.Hom N)
    {σ : Representation k D U} {τ : Representation k D U'} (f : σ.IntertwiningMap τ) :
    (M.externalTensor σ).ρ.IsIntertwiningMap (N.externalTensor τ).ρ
      (q.tensor (Hom.trivial Ad f.toLinearMap)).toLieModuleHom.toLinearMap := by
  rw [Hom.toLinearMap_tensor, Hom.toLinearMap_trivial, externalTensor_ρ, externalTensor_ρ]
  let h : (Representation.trivial k D V).IntertwiningMap (Representation.trivial k D V') :=
    ⟨q.toLieModuleHom.toLinearMap, fun _ ↦ rfl⟩
  -- The two type synonym equivalences in Hom.toLinearMap_trivial are identities.
  exact ⟨(h.tensor f).isIntertwining⟩

/-- Occurrence of an external tensor product depends only on the two isomorphism classes. -/
theorem externalTensor_isIrreducibleAdmissibleSubquotientOf_iff [Group D] [TopologicalSpace D]
    {σ : Representation k D U} {τ : Representation k D U'}
    {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
    {P : GKModule Ad W} (A : P.CommutingAction D)
    (q : M.Hom N) (hq : Function.Bijective q) (e : σ.Equiv τ) :
    (M.externalTensor σ).IsIrreducibleAdmissibleSubquotientOf A ↔
      (N.externalTensor τ).IsIrreducibleAdmissibleSubquotientOf A :=
  CommutingAction.isIrreducibleAdmissibleSubquotientOf_iff_of_bijective
    (q.tensor (Hom.trivial Ad e.toLinearMap))
    (q.externalTensor_intertwines e.toIntertwiningMap)
    (Hom.tensor_bijective hq (Hom.trivial_bijective e.toLinearEquiv.bijective))

end TauCeti.GKModule
