/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Action
public import TauCeti.RingTheory.Perfectoid.AMax.Galois
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Galois actions and scalar Frobenius on the localized period ring

The absolute Galois group acts on `B_max` through its action on the tilt, and Frobenius fixes
the `ℤ_ℓ` scalars. This file defines the algebra maps given by composing the two actions and
identifies the induced action on a tensor product with a representation.

## Provenance

Adapted from `src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The structure map `ℤ_ℓ → W(𝓞_ℂ_ℓ♭)` as an algebra. -/
abbrev tiltWittAlgebra : Algebra ℤ_[ℓ] (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :=
  (TauCeti.WittVector.padicIntHom ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)).toAlgebra

attribute [local instance] tiltWittAlgebra

/-- A chosen compatible system `ε` of primitive `ℓ`-power roots of unity in the tilt of `𝓞_ℂ_ℓ`. -/
def periodRootSystem : PreTilt 𝓞_ℂ_[ℓ] ℓ :=
  (PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[ℓ]) (p := ℓ)).choose

/-- `periodRootSystem ℓ` is a compatible system of primitive `ℓ`-power roots of unity. -/
theorem isPrimitiveRootSystem_periodRootSystem : (periodRootSystem ℓ).IsPrimitiveRootSystem :=
  (PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[ℓ]) (p := ℓ)).choose_spec

/-- Colmez's period ring `B_max = B⁺_max[1/t]` for `𝓞_ℂ_ℓ`, at the chosen `ε`. -/
abbrev BMax : Type _ := BMaxAwayPeriod ℓ (periodRootSystem ℓ)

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

variable {ℓ} {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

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
/-- The action of a local Galois element on `B_max` as an endomorphism over `ℤ_ℓ`. -/
def bMaxGaloisAlgHom (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : BMax ℓ →ₐ[ℤ_[ℓ]] BMax ℓ where
  toRingHom := bMaxGaloisAction ℓ s
  commutes' c := (bMaxGaloisAction_apply ℓ s (algebraMap ℤ_[ℓ] (BMax ℓ) c)).trans
    (BMaxAwayPeriod.mapMonoidHom_algebraMap_padicInt _ _ s c)

/-- Evaluate the scalar-linear Galois action by applying the underlying ring homomorphism. -/
@[simp]
theorem bMaxGaloisAlgHom_apply (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (x : BMax ℓ) :
    bMaxGaloisAlgHom ℓ s x = bMaxGaloisAction ℓ s x :=
  (rfl)

variable (ℓ) in
/-- The `ℤ_ℓ`-algebra endomorphism `φ ^ m ∘ s` of `B_max`, for `s ∈ Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
def frobGal (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : BMax ℓ →ₐ[ℤ_[ℓ]] BMax ℓ :=
  BMaxAwayPeriod.frobeniusAlgHom ℓ (periodRootSystem ℓ) ^ m * bMaxGaloisAlgHom ℓ s

/-- Evaluation of the Frobenius–Galois algebra map. -/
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

/-- The action of `g` on `B_max ⊗ V` through `j` is `frobGal ℓ 0 (j g) ⊗ ρ g`. -/
theorem periodAction_bMaxAction_apply (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) (g : Γ) (x : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    letI := bMaxAction j
    haveI := smulCommClass_bMaxAction j
    ρ.periodAction (BMax ℓ) g x =
      TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ g) x := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  rw [Representation.periodAction_apply]
  have h : (MulSemiringAction.toAlgHom ℤ_[ℓ] (BMax ℓ) g).toLinearMap =
      (frobGal ℓ 0 (j g)).toLinearMap := LinearMap.ext fun b ↦ by
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, MulSemiringAction.toAlgHom_apply,
      bMaxAction_smul_def j g b, frobGal_apply 0 (j g) b, pow_zero]
    exact (RingHom.id_apply _).symm
  rw [h]

end TauCeti.GaloisRep
