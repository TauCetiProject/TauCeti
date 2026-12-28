/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Action
public import TauCeti.RingTheory.Perfectoid.AMax.Galois
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.WittVector.Tensor.Map
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import TauCeti.NumberTheory.Padics.Complex.PreTilt.Basic

/-!
# Galois actions and scalar Frobenius on the localized period ring

The absolute Galois group acts on `B_max` through its action on the tilt, and Frobenius fixes
the `ℤ_ℓ` scalars. This file defines the algebra maps given by composing the two actions,
compares them with the corresponding maps on `W(𝓞_ℂ_ℓ♭) ⊗ O` for a coefficient ring `O`, and
identifies the induced action on a tensor product with a representation.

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

/-- A chosen compatible system `ε` of primitive `ℓ`-power roots of unity in the tilt of `𝓞_ℂ_ℓ`. -/
def periodRootSystem : PreTilt 𝓞_ℂ_[ℓ] ℓ :=
  (PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[ℓ]) (p := ℓ)).choose

/-- `periodRootSystem ℓ` is a compatible system of primitive `ℓ`-power roots of unity. -/
theorem isPrimitiveRootSystem_periodRootSystem : (periodRootSystem ℓ).IsPrimitiveRootSystem :=
  (PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[ℓ]) (p := ℓ)).choose_spec

/-- Colmez's period ring `B_max = B⁺_max[1/t]` for `𝓞_ℂ_ℓ`, at the chosen `ε`. -/
abbrev BMax : Type _ := BMaxAwayPeriod ℓ (periodRootSystem ℓ)

/-- `B_max` is flat over `ℤ_ℓ`, as an algebra over `ℚ_ℓ`. -/
instance flat_bMax : Module.Flat ℤ_[ℓ] (BMax ℓ) :=
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  .trans ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ)

/-- The action of `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` on `B_max`. -/
def bMaxGaloisAction : (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) →* (BMax ℓ →+* BMax ℓ) :=
  BMaxAwayPeriod.mapMonoidHom _
    (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
      (isPrimitiveRootSystem_periodRootSystem ℓ))

/-- Evaluate the Galois action on the localized period ring. -/
theorem bMaxGaloisAction_apply (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (x : BMax ℓ) :
    bMaxGaloisAction ℓ s x = BMaxAwayPeriod.mapMonoidHom _
      (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
        (isPrimitiveRootSystem_periodRootSystem ℓ)) s x :=
  (rfl)

/-- On the image of `W(𝓞_ℂ_ℓ♭)`, the Galois action on `B_max` is the map induced on Witt vectors. -/
@[simp]
theorem bMaxGaloisAction_algebraMap (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
    bMaxGaloisAction ℓ s (algebraMap _ (BMax ℓ) w) = algebraMap _ (BMax ℓ)
      (WittVector.map (PreTilt.map ℓ (PadicComplexInt.galoisEquiv s).toRingHom) w) := by
  rw [bMaxGaloisAction_apply, BMaxAwayPeriod.mapMonoidHom_algebraMap_wittVector,
    RingEquiv.toRingHom_eq_coe, PadicComplexInt.map_galoisEquiv_eq_smul]

variable {ℓ} {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

/-- The scalar action through `j` for the chosen local period ring. -/
@[expose, instance_reducible]
def bMaxAction (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) : MulSemiringAction Γ (BMax ℓ) :=
  BMaxAwayPeriod.mulSemiringActionComp _
    (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
      (isPrimitiveRootSystem_periodRootSystem ℓ)) j

/-- The pulled-back action on `B_max` is the local Galois action. -/
theorem bMaxAction_smul_def (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (g : Γ) (x : BMax ℓ) :
    letI := bMaxAction j
    g • x = bMaxGaloisAction ℓ (j g) x :=
  (BMaxAwayPeriod.mulSemiringActionComp_smul_def _
    (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
      (isPrimitiveRootSystem_periodRootSystem ℓ)) j g x).trans
    (bMaxGaloisAction_apply ℓ (j g) x).symm

/-- The action of `Γ` on `B_max` is `ℤ_ℓ`-linear. -/
theorem smulCommClass_bMaxAction (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) :
    letI := bMaxAction j
    SMulCommClass Γ ℤ_[ℓ] (BMax ℓ) :=
  BMaxAwayPeriod.smulCommClass_mulSemiringActionComp _
    (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
      (isPrimitiveRootSystem_periodRootSystem ℓ)) j

variable (ℓ) in
/-- The action of a local Galois element on `B_max` as an endomorphism over `ℤ_ℓ`: the algebra
map `MulSemiringAction.toAlgHom` of the action `bMaxAction` through the identity. -/
def bMaxGaloisAlgHom (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : BMax ℓ →ₐ[ℤ_[ℓ]] BMax ℓ :=
  letI := bMaxAction (MonoidHom.id (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
  haveI := smulCommClass_bMaxAction (MonoidHom.id (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
  MulSemiringAction.toAlgHom ℤ_[ℓ] (BMax ℓ) s

/-- Evaluate the scalar-linear Galois action by applying the underlying ring homomorphism. -/
@[simp]
theorem bMaxGaloisAlgHom_apply (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (x : BMax ℓ) :
    bMaxGaloisAlgHom ℓ s x = bMaxGaloisAction ℓ s x :=
  bMaxAction_smul_def (MonoidHom.id (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) s x

variable (ℓ) in
/-- The `ℤ_ℓ`-algebra endomorphism `φ ^ m ∘ s` of `B_max`, for `s ∈ Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
def frobGal (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : BMax ℓ →ₐ[ℤ_[ℓ]] BMax ℓ :=
  BMaxAwayPeriod.frobeniusAlgHom ℓ (periodRootSystem ℓ) ^ m * bMaxGaloisAlgHom ℓ s

/-- Evaluation of the Frobenius–Galois algebra map. -/
@[simp]
theorem frobGal_apply (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (x : BMax ℓ) :
    frobGal ℓ m s x =
      (BMaxAwayPeriod.frobenius ℓ (periodRootSystem ℓ) ^ m) (bMaxGaloisAction ℓ s x) := by
  let φ := BMaxAwayPeriod.frobeniusAlgHom ℓ (periodRootSystem ℓ)
  let σ := bMaxGaloisAlgHom ℓ s
  let f := BMaxAwayPeriod.frobenius ℓ (periodRootSystem ℓ)
  calc
    frobGal ℓ m s x = (φ ^ m) (σ x) := AlgHom.mul_apply (φ ^ m) σ x
    _ = (⇑φ)^[m] (σ x) := congrFun (AlgHom.coe_pow φ m) (σ x)
    _ = (⇑φ)^[m] (bMaxGaloisAction ℓ s x) :=
      congrArg ((⇑φ)^[m]) (bMaxGaloisAlgHom_apply (ℓ := ℓ) s x)
    _ = (⇑f)^[m] (bMaxGaloisAction ℓ s x) :=
      congrFun (congrArg (fun k : BMax ℓ → BMax ℓ ↦ k^[m])
        (funext (BMaxAwayPeriod.frobeniusAlgHom_apply ℓ (periodRootSystem ℓ)))) _
    _ = _ := (congrFun (RingHom.coe_pow f m) _).symm

/-- `frobGal ℓ m s` on the image of `W(𝓞_ℂ_ℓ♭)`: the Witt vector Frobenius iterated `m` times after
the map induced by `s`. -/
theorem frobGal_algebraMap (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
    frobGal ℓ m s (algebraMap _ (BMax ℓ) w) = algebraMap _ (BMax ℓ) (WittVector.frobenius^[m]
      (WittVector.map (PreTilt.map ℓ (PadicComplexInt.galoisEquiv s).toRingHom) w)) := by
  rw [frobGal_apply, bMaxGaloisAction_algebraMap, RingHom.coe_pow,
    BMaxAwayPeriod.iterate_frobenius_algebraMap_wittVector]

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
/-- The scalar-linear Galois action of `1` is the identity. -/
theorem bMaxGaloisAlgHom_one : bMaxGaloisAlgHom ℓ 1 = 1 :=
  AlgHom.ext fun x ↦ by
    rw [bMaxGaloisAlgHom_apply, map_one, RingHom.one_def, RingHom.id_apply, AlgHom.one_apply]

/-- The scalar-linear Galois action is multiplicative. -/
theorem bMaxGaloisAlgHom_mul (s t : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :
    bMaxGaloisAlgHom ℓ (s * t) = bMaxGaloisAlgHom ℓ s * bMaxGaloisAlgHom ℓ t :=
  AlgHom.ext fun x ↦ by
    rw [AlgHom.mul_apply, bMaxGaloisAlgHom_apply, bMaxGaloisAlgHom_apply, bMaxGaloisAlgHom_apply,
      map_mul, RingHom.mul_def, RingHom.comp_apply]

/-- Powers of Frobenius commute with the Galois action on `B_max`. -/
theorem frobenius_pow_bMaxGaloisAction (n : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (y : BMax ℓ) :
    (BMaxAwayPeriod.frobenius ℓ (periodRootSystem ℓ) ^ n) (bMaxGaloisAction ℓ s y) =
      bMaxGaloisAction ℓ s ((BMaxAwayPeriod.frobenius ℓ (periodRootSystem ℓ) ^ n) y) := by
  induction n with
  | zero => rw [pow_zero, RingHom.one_def, RingHom.id_apply, RingHom.id_apply]
  | succ n ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, RingHom.comp_apply, ih,
      bMaxGaloisAction_apply, bMaxGaloisAction_apply, BMaxAwayPeriod.frobenius_mapMonoidHom]

variable (ℓ) in
/-- `φ ^ 0 ∘ 1` is the identity. -/
theorem frobGal_zero_one : frobGal ℓ 0 1 = 1 :=
  AlgHom.ext fun x ↦ by
    rw [frobGal_apply, pow_zero, map_one, RingHom.one_def, RingHom.id_apply, RingHom.id_apply,
      AlgHom.one_apply]

/-- `(φ ^ m ∘ s) ∘ (φ ^ n ∘ t) = φ ^ (m + n) ∘ (s * t)`, since Frobenius commutes with the Galois
action. -/
theorem frobGal_mul (m n : ℕ) (s t : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :
    frobGal ℓ m s * frobGal ℓ n t = frobGal ℓ (m + n) (s * t) :=
  AlgHom.ext fun x ↦ by
    rw [AlgHom.mul_apply, frobGal_apply, frobGal_apply, frobGal_apply,
      ← frobenius_pow_bMaxGaloisAction n s, pow_add, map_mul, RingHom.mul_def, RingHom.mul_def,
      RingHom.comp_apply, RingHom.comp_apply]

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
  rw [MulSemiringAction.toAlgHom_apply, bMaxAction_smul_def, frobGal_apply, pow_zero,
    RingHom.one_def, RingHom.id_apply]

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
