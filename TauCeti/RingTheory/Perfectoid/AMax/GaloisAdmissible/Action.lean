/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Basic
public import TauCeti.RingTheory.WittVector.Tensor.Map
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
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

/-- The ring of integers `𝓞_ℂ_ℓ` of `ℂ_ℓ`, by definition `𝓞_ℂ_[ℓ]`, for use as the ring of the
period ring `BMax ℓ`. The scoped instances below are the existing instances of `𝓞_ℂ_[ℓ]`, each given
as a single constant applied to `ℓ`. This is not a new object; it is there for the time taken by
Lean's kernel.

The concrete need is the following. The type `𝓞_ℂ_[ℓ]` contains the field structure of `ℂ_ℓ`,
including its proofs. Lean replaces these proofs by auxiliary constants in the value of a
definition, but not in its type. For a definition with an argument in
`Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V)`, such as `GaloisRep.IsLinearFrob`, the kernel then
compares two copies of the ring structure of `B_max` that differ in these proofs, and unfolds both.
With `𝓞_ℂ_[ℓ]` in place of `PeriodBase ℓ`, checking `GaloisAdmissible/Basic.lean` took minutes
instead of seconds. -/
abbrev PeriodBase (ℓ : ℕ) [Fact ℓ.Prime] : Type := 𝓞_ℂ_[ℓ]

namespace PeriodBase

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The ring structure of `𝓞_ℂ_ℓ`. -/
scoped instance (priority := high) instCommRing : CommRing (PeriodBase ℓ) :=
  ValuationSubring.instCommRingSubtypeMem _

/-- `ℓ` is not a unit in `𝓞_ℂ_ℓ`. -/
scoped instance (priority := high) instFactNotIsUnit : Fact ¬IsUnit (ℓ : PeriodBase ℓ) :=
  inferInstanceAs (Fact ¬IsUnit (ℓ : 𝓞_ℂ_[ℓ]))

/-- `𝓞_ℂ_ℓ` is `ℓ`-adically complete. -/
scoped instance (priority := high) instIsAdicComplete :
    IsAdicComplete (Ideal.span {(ℓ : PeriodBase ℓ)}) (PeriodBase ℓ) :=
  PadicComplexInt.isAdicComplete_span_p ℓ

/-- The action of `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` on `𝓞_ℂ_ℓ`. -/
scoped instance (priority := high) instMulSemiringAction :
    MulSemiringAction (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (PeriodBase ℓ) :=
  PadicComplexInt.instMulSemiringAction

end PeriodBase

open scoped PeriodBase

/-- The period ring `B_max` of `𝓞_ℂ_ℓ`. -/
abbrev BMax (ℓ : ℕ) [Fact ℓ.Prime] : Type := Perfectoid.BMax ℓ (PeriodBase ℓ)

/-- `B_max` is flat over `ℤ_ℓ`. -/
instance flat_bMax (ℓ : ℕ) [Fact ℓ.Prime] : Module.Flat ℤ_[ℓ] (BMax ℓ) :=
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  .trans ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ)

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

/-- The action of `Γ` on `B_max` through `j` and the action of `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
@[expose, instance_reducible]
def bMaxAction (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) : MulSemiringAction Γ (BMax ℓ) :=
  Perfectoid.BMax.mulSemiringActionComp ℓ (PeriodBase ℓ) j

/-- The action of `Γ` on `B_max` is `ℤ_ℓ`-linear. -/
theorem smulCommClass_bMaxAction (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) :
    letI := bMaxAction j
    SMulCommClass Γ ℤ_[ℓ] (BMax ℓ) :=
  Perfectoid.BMax.smulCommClass_mulSemiringActionComp ℓ (PeriodBase ℓ) j

/-- In the action of `Γ` on `B_max` through `j`, an element `g` acts as `j g`. -/
theorem bMaxAction_smul_def (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (g : Γ) (x : BMax ℓ) :
    letI := bMaxAction j
    g • x = j g • x :=
  Perfectoid.BMax.mulSemiringActionComp_smul_def ℓ (PeriodBase ℓ) j g x

variable (ℓ) in
/-- The `ℤ_ℓ`-algebra endomorphism `φ ^ m ∘ s` of `B_max`, for `s ∈ Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
def frobGal (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : BMax ℓ →ₐ[ℤ_[ℓ]] BMax ℓ :=
  (Perfectoid.BMax.frobenius ℓ (PeriodBase ℓ)).restrictScalars ℤ_[ℓ] ^ m *
    MulSemiringAction.toAlgHom ℤ_[ℓ] (BMax ℓ) s

/-- Evaluation of the Frobenius–Galois algebra map. -/
@[simp]
theorem frobGal_apply (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (x : BMax ℓ) :
    frobGal ℓ m s x = (Perfectoid.BMax.frobenius ℓ (PeriodBase ℓ))^[m] (s • x) :=
  congrFun (AlgHom.coe_pow
    ((Perfectoid.BMax.frobenius ℓ (PeriodBase ℓ)).restrictScalars ℤ_[ℓ]) m) (s • x)

/-- `frobGal ℓ m s` on the image of `W(𝓞_ℂ_ℓ♭)`: the Witt vector Frobenius iterated `m` times after
the map induced by `s`. -/
theorem frobGal_algebraMap (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
    frobGal ℓ m s (algebraMap _ (BMax ℓ) w) = algebraMap _ (BMax ℓ) (WittVector.frobenius^[m]
      (WittVector.map (PreTilt.map ℓ (PadicComplexInt.galoisEquiv s).toRingHom) w)) := by
  rw [frobGal_apply, Perfectoid.BMax.smul_algebraMap_wittVector,
    PadicComplexInt.toRingHom_eq_galoisEquiv,
    Perfectoid.BMax.iterate_frobenius_algebraMap_wittVector]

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
      Perfectoid.BMax.iterate_frobenius_smul_iterate_frobenius_smul]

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
