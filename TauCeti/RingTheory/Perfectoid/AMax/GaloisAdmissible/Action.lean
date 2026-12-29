/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax
public import TauCeti.RingTheory.WittVector.Tensor.Map
import TauCeti.NumberTheory.Padics.Complex.PreTilt.Basic

/-!
# Galois actions and scalar Frobenius on the localized period ring

The absolute Galois group of `ℚ_ℓ` acts on the period ring `B_max` of `𝓞_ℂ_ℓ`, and this action
commutes with Frobenius; both are `ℤ_ℓ`-linear. This file defines the algebra maps given by
composing the two, compares them with the corresponding maps on `W(𝓞_ℂ_ℓ♭) ⊗ O` for a coefficient
ring `O`, and identifies the induced action on a tensor product with a representation.

## Provenance

Adapted from `src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
`periodTensorMap` is adapted from `toBmaxTensor` in `src/Lib/PadicHodge/Characters.lean` there.
-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology
open scoped TauCeti.Perfectoid.ACris

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The period ring `B_max` of `𝓞_ℂ_ℓ`: the localization of `B⁺_max` at the nonzero elements of its
cyclotomic period line. -/
abbrev BMax : Type _ := Perfectoid.Canonical.BMax ℓ 𝓞_ℂ_[ℓ]

variable {ℓ} {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

/-- The action of `Γ` on `B_max` through `j` and the action of `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
@[expose, instance_reducible]
def bMaxAction (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) : MulSemiringAction Γ (BMax ℓ) :=
  MulSemiringAction.compHom (BMax ℓ) j

/-- The pulled-back action on `B_max` is the local Galois action. -/
theorem bMaxAction_smul_def (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (g : Γ) (x : BMax ℓ) :
    letI := bMaxAction j
    g • x = j g • x :=
  rfl

/-- The action of `Γ` on `B_max` is `ℤ_ℓ`-linear. -/
theorem smulCommClass_bMaxAction (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) :
    letI := bMaxAction j
    SMulCommClass Γ ℤ_[ℓ] (BMax ℓ) :=
  SMul.comp.smulCommClass j

variable (ℓ) in
/-- The `ℤ_ℓ`-algebra endomorphism `φ ^ m ∘ s` of `B_max`, for `s ∈ Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
def frobGal (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : BMax ℓ →ₐ[ℤ_[ℓ]] BMax ℓ :=
  (Perfectoid.Canonical.BMax.frobenius ℓ 𝓞_ℂ_[ℓ]).restrictScalars ℤ_[ℓ] ^ m *
    MulSemiringAction.toAlgHom ℤ_[ℓ] (BMax ℓ) s

/-- Evaluation of the Frobenius–Galois algebra map. -/
@[simp]
theorem frobGal_apply (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (x : BMax ℓ) :
    frobGal ℓ m s x = (Perfectoid.Canonical.BMax.frobenius ℓ 𝓞_ℂ_[ℓ])^[m] (s • x) :=
  congrFun (AlgHom.coe_pow
    ((Perfectoid.Canonical.BMax.frobenius ℓ 𝓞_ℂ_[ℓ]).restrictScalars ℤ_[ℓ]) m) (s • x)

/-- `frobGal ℓ m s` on the image of `W(𝓞_ℂ_ℓ♭)`: the Witt vector Frobenius iterated `m` times after
the map induced by `s`. -/
theorem frobGal_algebraMap (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
    frobGal ℓ m s (algebraMap _ (BMax ℓ) w) = algebraMap _ (BMax ℓ) (WittVector.frobenius^[m]
      (WittVector.map (PreTilt.map ℓ (PadicComplexInt.galoisEquiv s).toRingHom) w)) := by
  rw [frobGal_apply, Perfectoid.Canonical.BMax.smul_algebraMap_wittVector,
    PadicComplexInt.toRingHom_eq_galoisEquiv,
    Perfectoid.Canonical.BMax.iterate_frobenius_algebraMap_wittVector]

/-- The map `W(𝓞_ℂ_ℓ♭) ⊗ O → B_max ⊗ ℚ_ℓᵃˡᵍ` for a coefficient ring `O`. -/
def periodTensorMap (O : PadicAlgCl.CoeffRing ℓ) :
    WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ) ⊗[ℤ_[ℓ]] O.val →ₐ[ℤ_[ℓ]] BMax ℓ ⊗[ℤ_[ℓ]] PadicAlgCl ℓ :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℤ_[ℓ] _ (BMax ℓ)) O.val.val

/-- `periodTensorMap` on pure tensors. -/
@[simp]
theorem periodTensorMap_tmul (O : PadicAlgCl.CoeffRing ℓ) (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ))
    (t : O.val) :
    periodTensorMap O (w ⊗ₜ t) = algebraMap _ (BMax ℓ) w ⊗ₜ[ℤ_[ℓ]] (t : PadicAlgCl ℓ) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- `periodTensorMap` intertwines `φ ^ m ∘ s` on Witt vectors with `frobGal ℓ m s`. -/
theorem periodTensorMap_frobeniusTensor_pow_mapTensor (O : PadicAlgCl.CoeffRing ℓ) (m : ℕ)
    (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (y : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ) ⊗[ℤ_[ℓ]] O.val) :
    periodTensorMap O ((TauCeti.WittVector.frobeniusTensor ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ) O.val ^ m)
        (TauCeti.WittVector.mapTensor ℓ O.val
          (PreTilt.map ℓ (PadicComplexInt.galoisEquiv s).toRingHom) y)) =
      (frobGal ℓ m s).toLinearMap.rTensor (PadicAlgCl ℓ) (periodTensorMap O y) := by
  induction y using TensorProduct.inductionOn with
  | tmul w t =>
    rw [TauCeti.WittVector.mapTensor_tmul, TauCeti.WittVector.frobeniusTensor_pow_tmul,
      periodTensorMap_tmul, periodTensorMap_tmul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, frobGal_algebraMap]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]

variable (ℓ) in
/-- `φ ^ 0 ∘ 1` is the identity. -/
theorem frobGal_zero_one : frobGal ℓ 0 1 = 1 :=
  AlgHom.ext fun x ↦ by
    rw [frobGal_apply, Function.iterate_zero_apply,
      one_smul (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) x, AlgHom.one_apply]

/-- `(φ ^ m ∘ s) ∘ (φ ^ n ∘ t) = φ ^ (m + n) ∘ (s * t)`, since Frobenius commutes with the Galois
action. -/
theorem frobGal_mul (m n : ℕ) (s t : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :
    frobGal ℓ m s * frobGal ℓ n t = frobGal ℓ (m + n) (s * t) :=
  AlgHom.ext fun x ↦ by
    rw [AlgHom.mul_apply, frobGal_apply, frobGal_apply, frobGal_apply,
      Perfectoid.Canonical.BMax.frobenius_pow_comp_smul_comp]

/-- Composing two operators `φ ^ m (s) ⊗ a` and `φ ^ n (t) ⊗ b` of `B_max ⊗ V`. -/
theorem map_frobGal_map_frobGal (m n : ℕ) (s t : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (a b : V →ₗ[ℤ_[ℓ]] V) (x : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    TensorProduct.map (frobGal ℓ m s).toLinearMap a
        (TensorProduct.map (frobGal ℓ n t).toLinearMap b x) =
      TensorProduct.map (frobGal ℓ (m + n) (s * t)).toLinearMap (a ∘ₗ b) x := by
  rw [← frobGal_mul, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  congr 2

/-- With the action of `Γ` on `B_max` through `j`, `g` acts by `frobGal ℓ 0 (j g)`. -/
theorem toAlgHom_bMaxAction (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (g : Γ) :
    letI := bMaxAction j
    haveI := smulCommClass_bMaxAction j
    MulSemiringAction.toAlgHom ℤ_[ℓ] (BMax ℓ) g = frobGal ℓ 0 (j g) := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  refine AlgHom.ext fun x ↦ ?_
  rw [MulSemiringAction.toAlgHom_apply, bMaxAction_smul_def, frobGal_apply,
    Function.iterate_zero_apply]

/-- The action of `g` on `B_max ⊗ V` through `j` is `frobGal ℓ 0 (j g) ⊗ ρ g`. -/
theorem periodAction_bMaxAction_apply (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) (g : Γ) (x : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    letI := bMaxAction j
    haveI := smulCommClass_bMaxAction j
    ρ.periodAction (BMax ℓ) g x =
      TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ g) x := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  rw [Representation.periodAction_apply, toAlgHom_bMaxAction]

end TauCeti.GaloisRep
