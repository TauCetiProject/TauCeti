/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.CoefficientFrobenius

/-!
# Base change of free delta algebras

Extending the coefficients commutes with adjoining the delta variables.
In particular, the coefficient twist is the right inclusion in a tensor
product. This is an ordinary base change, with no flatness hypothesis.
-/

public noncomputable section

open TensorProduct

namespace TauCeti.FreeDeltaAlgebra

variable (p : ℕ) (A B S : Type*) [CommRing A] [CommRing B] [Algebra A B]

local notation "F" => FreeDeltaAlgebra p A S
local notation "G" => FreeDeltaAlgebra p B S
local notation "T" => B ⊗[A] F
local notation "ι" => map p (algebraMap A B) (@id S)

private def extend : T →ₐ[B] G :=
  letI := ((algebraMap B G).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B G := IsScalarTower.of_algebraMap_eq' rfl
  let g : F →ₐ[A] G := { toRingHom := ι, commutes' := map_algebraMap p _ _ }
  Algebra.TensorProduct.lift (Algebra.ofId _ _) g fun _ _ ↦ Commute.all _ _

private theorem extend_tmul (b : B) (x : F) :
    extend p A B S (b ⊗ₜ[A] x) = algebraMap B G b * (ι) x :=
  rfl

private def descend : G →ₐ[B] T where
  toRingHom := eval₂ p (algebraMap B T) fun s n ↦ 1 ⊗ₜ[A] X s n
  commutes' := eval₂_algebraMap _ _ _

private theorem descend_X (s : S) (n : ℕ) :
    descend p A B S (X s n) = 1 ⊗ₜ[A] X s n :=
  eval₂_X _ _ _ _ _

private theorem descend_map (x : F) :
    descend p A B S ((ι) x) = 1 ⊗ₜ[A] x := by
  have he : (descend p A B S).toRingHom.comp (ι) =
      (Algebra.TensorProduct.includeRight : F →ₐ[A] T).toRingHom := by
    apply ringHom_ext
    · intro a
      rw [RingHom.comp_apply, map_algebraMap]
      change descend p A B S _ = Algebra.TensorProduct.includeRight _
      rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply A B T]
    · intro s n
      rw [RingHom.comp_apply, map_X]
      exact descend_X p A B S s n
  exact DFunLike.congr_fun he x

/-- Extension of coefficients commutes with the free delta algebra. -/
def baseChangeEquiv : T ≃ₐ[B] G :=
  AlgEquiv.ofAlgHom (extend p A B S) (descend p A B S)
    (by
      apply algHom_ext
      intro s n
      rw [AlgHom.comp_apply, descend_X, extend_tmul, map_X, map_one, one_mul]
      rfl)
    (by
      apply Algebra.TensorProduct.ext'
      intro b x
      rw [AlgHom.comp_apply, extend_tmul, map_mul, AlgHom.commutes, descend_map,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
      rfl)

@[simp]
theorem baseChangeEquiv_tmul (b : B) (x : F) :
    baseChangeEquiv p A B S (b ⊗ₜ[A] x) = algebraMap B G b * (ι) x :=
  extend_tmul _ _ _ _ _ _

@[simp]
theorem baseChangeEquiv_symm_X (s : S) (n : ℕ) :
    (baseChangeEquiv p A B S).symm (X s n) = 1 ⊗ₜ[A] X s n :=
  descend_X _ _ _ _ _ _

variable [Fact p.Prime] [DeltaRing p A]

local notation "φ" => RingHom.toAlgebra (DeltaRing.frobenius p A)

/-- The coefficient Frobenius is the right inclusion for extension by Frobenius.
We specify the left module structure explicitly to distinguish the twist from
the ordinary self-algebra structure. -/
theorem frobeniusTwist_tmul (a : A) (x : F) :
    @baseChangeEquiv p A A S _ _ (φ)
      (@TensorProduct.tmul A _ A F _ _ (φ).toModule _ a x) =
      algebraMap A F a * coefficientFrobenius p A S x := by
  have h : map p (DeltaRing.frobenius p A) (@id S) = coefficientFrobenius p A S := by
    apply ringHom_ext <;> intros <;> simp
  rw [@baseChangeEquiv_tmul p A A S _ _ (φ)]
  exact congrArg (algebraMap A F a * ·) (DFunLike.congr_fun h x)

/-- On pure tensors the substitution after identifying the twist is relative Frobenius. -/
theorem frobeniusSubst_twist_tmul (a : A) (x : F) :
    frobeniusSubst p (RingHom.id A) id (@baseChangeEquiv p A A S _ _ (φ)
      (@TensorProduct.tmul A _ A F _ _ (φ).toModule _ a x)) =
      algebraMap A F a * DeltaRing.frobenius p F x := by
  rw [frobeniusTwist_tmul, map_mul, frobeniusSubst_algebraMap, RingHom.id_apply,
    ← RingHom.comp_apply _ (coefficientFrobenius p A S),
    frobeniusSubst_comp_coefficientFrobenius]

open DeltaRing

variable [DeltaRing p B] (h : IsDeltaMap p (algebraMap A B))

local notation "δT" => tensorProduct p h (isDeltaMap_algebraMap (S := S))

/-- The inverse base-change map respects the delta operations. -/
theorem isDeltaMap_baseChangeEquiv_symm :
    letI : DeltaRing p T := δT
    IsDeltaMap p ((baseChangeEquiv p A B S).symm : G →+* T) := by
  let : DeltaRing p T := δT
  have hl : IsDeltaMap p (algebraMap B T) :=
    isDeltaMap_includeLeft_tensorProduct h isDeltaMap_algebraMap
  have hr := isDeltaMap_includeRight_tensorProduct h
    (isDeltaMap_algebraMap (p := p) (B := A) (S := S))
  apply (isDeltaMap_eval₂_iff _ (fun s n ↦ (1 : B) ⊗ₜ[A] (X s n : F)) hl).mpr
  intro s n
  exact (congrArg (Algebra.TensorProduct.includeRight : F →ₐ[A] T)
    (delta_X s n).symm).trans (hr.map_delta _)

/-- Scalar extension to a delta algebra is an isomorphism of delta algebras. -/
theorem isDeltaMap_baseChangeEquiv :
    letI : DeltaRing p T := δT
    IsDeltaMap p (baseChangeEquiv p A B S : T →+* G) := by
  let : DeltaRing p T := δT
  let e := baseChangeEquiv p A B S
  constructor
  intro x
  apply e.symm.injective
  change e.symm (e (delta p x)) = e.symm (delta p (e x))
  have he : e.symm (delta p (e x)) = delta p (e.symm (e x)) :=
    (isDeltaMap_baseChangeEquiv_symm p A B S h).map_delta _
  rw [he, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

end TauCeti.FreeDeltaAlgebra
