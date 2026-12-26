/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RingTheory.Connection.Basic

/-!
# Contraction of module connections

A linear functional on the differential module of a connection contracts its one-form factor.
The resulting base-linear operator satisfies the Leibniz rule with symbol given by the
composite of the functional and the defining derivation.
-/

public section

namespace TauCeti.ModuleConnection

variable {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Contract a connection with a linear functional on its differential module. -/
noncomputable def contract (c : ModuleConnection d M) : (Ω →ₗ[A] A) →ₗ[A] Module.End R M :=
  c.toLinearMap.lcomp A M ∘ₗ LinearMap.restrictScalarsₗ R A _ _ A ∘ₗ LinearMap.tensorComponent

/-- The value of a contracted connection is the right tensor component of the connection value. -/
theorem contract_apply (c : ModuleConnection d M) (φ : Ω →ₗ[A] A) (m : M) :
    c.contract φ m = LinearMap.tensorComponent φ (c m) := by
  simp only [contract, LinearMap.comp_apply, LinearMap.lcomp_apply,
    LinearMap.restrictScalarsₗ_apply, LinearMap.restrictScalars_apply, toLinearMap_apply]

/-- The Leibniz rule for contraction uses the derivation followed by the functional. -/
@[simp]
theorem contract_leibniz (c : ModuleConnection d M) (φ : Ω →ₗ[A] A) (a : A) (m : M) :
    c.contract φ (a • m) = a • c.contract φ m + φ (d a) • m := by
  simp [contract_apply]

/-- Every contraction vanishes on a section whose connection is zero. -/
theorem contract_apply_eq_zero_of_apply_eq_zero (c : ModuleConnection d M) (φ : Ω →ₗ[A] A)
    {m : M} (hm : c m = 0) : c.contract φ m = 0 := by
  simp [contract_apply, hm]

/-- Contracting the canonical scalar connection gives the pushforward of the derivation. -/
@[simp]
theorem contract_moduleConnection [IsScalarTower R A Ω] (φ : Ω →ₗ[A] A) :
    d.moduleConnection.contract φ = (φ.compDer d).toLinearMap := by
  ext a
  simp [contract_apply]

/-- Let `f : M → Q` be horizontal along `φ : Ω → Ω'`, and let the linear forms `ψ` on `Ω` and `ψ'`
on `Ω'` satisfy `ψ' (φ ω) = u * g (ψ ω)`. Then the contracted connections satisfy
`∇'_ψ' (f m) = u • f (∇_ψ m)`. For `ψ` and `ψ'` dual to `dt` this is the chain rule, with `u` the
derivative of `g t`. -/
theorem IsSemilinearHorizontal.contract {S B Ω' Q : Type*} [CommSemiring S] [CommSemiring B]
    [Algebra S B] [AddCommMonoid Ω'] [Module B Ω'] [Module S Ω'] {d' : Derivation S B Ω'}
    {g : A →+* B} [AddCommMonoid Q] [Module B Q] [Module S Q] [IsScalarTower S B Q]
    {c : ModuleConnection d M} {c' : ModuleConnection d' Q} {φ : Ω →ₛₗ[g] Ω'} {f : M →ₛₗ[g] Q}
    (hf : c.IsSemilinearHorizontal c' φ f) {ψ : Ω →ₗ[A] A} {ψ' : Ω' →ₗ[B] B} {u : B}
    (hψ : ∀ ω, ψ' (φ ω) = u * g (ψ ω)) (m : M) :
    c'.contract ψ' (f m) = u • f (c.contract ψ m) := by
  rw [contract_apply, contract_apply, (isSemilinearHorizontal_iff c c' φ f).mp hf m]
  induction c m using TensorProduct.inductionOn with
  | tmul m ω => simp [hψ, mul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

variable [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- A horizontal linear map intertwines contraction by every functional. -/
theorem IsHorizontal.contract {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (φ : Ω →ₗ[A] A) (m : M) :
    c'.contract φ (f m) = f (c.contract φ m) := by
  simpa using ((isSemilinearHorizontal_id_iff c c' f).mpr hf).contract (ψ := φ) (ψ' := φ) (u := 1)
    (by simp) m

end TauCeti.ModuleConnection
