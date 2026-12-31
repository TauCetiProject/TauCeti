/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Hom
public import TauCeti.RingTheory.Connection.LeftForm
public import TauCeti.RingTheory.Connection.Quotient
public import TauCeti.RingTheory.Connection.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Map

/-!
# Operations on connections with the forms on the left

`TauCeti.ModuleConnection.leftForm` writes a connection as `∇ : M → Ω ⊗ M`. This file gives the
contractions, tensor products and Hom in this convention.

## Main results

* `TauCeti.ModuleConnection.leftForm_tensor_tmul`:
  `∇ (m ⊗ n) = ∇ m ⊗ n + τ (m ⊗ ∇ n)`, where `τ` exchanges `M` and `Ω`.
* `TauCeti.ModuleConnection.contract_eq_lid_rTensor_leftForm`: contraction with `φ : Ω →ₗ[A] A`
  expressed via `leftForm`.
* `TauCeti.ModuleConnection.lTensorHomToHomLTensor_leftForm_hom`:
  `(∇ φ) (m) = ∇ (φ m) - (1 ⊗ φ) (∇ m)`.
* `TauCeti.ModuleConnection.leftForm_moduleConnection`: `d.moduleConnection.leftForm a = d a ⊗ 1`.
* `TauCeti.ModuleConnection.lTensorHomToHomLTensor_leftForm_dual`:
  `(∇ f) (m) = d (f m) ⊗ 1 - (1 ⊗ f) (∇ m)`.
* `TauCeti.ModuleConnection.leftForm_quotient_mk` and `TauCeti.ModuleConnection.leftForm_restrict`:
  the left form on quotient and restricted connections.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (1.0) and (1.1).
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

section Semiring

variable {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid Ω]
  [Module A Ω] [Module R Ω] [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
  {d : Derivation R A Ω}

/-- **The tensor product connection with the forms on the left**:
`∇ (m ⊗ n) = ∇ m ⊗ n + τ (m ⊗ ∇ n)`, where `τ : M ⊗ (Ω ⊗ N) ≃ Ω ⊗ (M ⊗ N)` exchanges the first two
factors. -/
theorem leftForm_tensor_tmul (c : ModuleConnection d M) (c' : ModuleConnection d N) (m : M)
    (n : N) :
    (c.tensor c').leftForm (m ⊗ₜ n) = TensorProduct.assoc A Ω M N (c.leftForm m ⊗ₜ n) +
      TensorProduct.leftComm A M Ω N (m ⊗ₜ c'.leftForm n) := by
  rw [leftForm_apply, tensor_tmul, map_add, leftForm_apply, leftForm_apply]
  congr 1
  · induction c m using TensorProduct.inductionOn with
    | tmul x ω => simp
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  · induction c' n using TensorProduct.inductionOn with
    | tmul x ω => simp
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]

/-- Contracting a connection with `φ : Ω →ₗ[A] A` contracts its left form on the left. -/
theorem contract_eq_lid_rTensor_leftForm [Module R M] [IsScalarTower R A M]
    (c : ModuleConnection d M) (φ : Ω →ₗ[A] A) (m : M) :
    c.contract φ m = TensorProduct.lid A M (φ.rTensor M (c.leftForm m)) := by
  rw [contract_apply, LinearMap.tensorComponent_def, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, leftForm_apply, LinearMap.rTensor_comm, TensorProduct.lid_comm]

end Semiring

/-- **The Hom connection with the forms on the left**: `(∇ φ) (m) = ∇ (φ m) - (1 ⊗ φ) (∇ m)`. -/
theorem lTensorHomToHomLTensor_leftForm_hom {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommGroup Ω] [Module A Ω] [Module R Ω] [AddCommMonoid M] [Module A M]
    [AddCommGroup N] [Module A N] [Module.Projective A M] [Module.Finite A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (c' : ModuleConnection d N) (φ : M →ₗ[A] N)
    (m : M) :
    lTensorHomToHomLTensor (.id A) M Ω N ((c.hom c').leftForm φ) m =
      c'.leftForm (φ m) - φ.lTensor Ω (c.leftForm m) := by
  rw [leftForm_apply, lTensorHomToHomLTensor_comm_apply, rTensorHomToHomRTensor_hom, map_sub,
    leftForm_apply, leftForm_apply, LinearMap.lTensor_comm]

/-- The left form of the unit connection `d.moduleConnection` sends `a` to `d a ⊗ 1`. -/
theorem leftForm_moduleConnection {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω] (d : Derivation R A Ω) (a : A) :
    d.moduleConnection.leftForm a = d a ⊗ₜ[A] (1 : A) := by
  rw [leftForm_apply, Derivation.moduleConnection_apply, TensorProduct.comm_tmul]

/-- **The dual connection with the forms on the left**:
`(∇ f) (m) = d (f m) ⊗ 1 - (1 ⊗ f) (∇ m)`. -/
theorem lTensorHomToHomLTensor_leftForm_dual {R A Ω M : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] [AddCommGroup Ω] [Module A Ω] [Module R Ω] [AddCommMonoid M] [Module A M]
    [Module.Projective A M] [Module.Finite A M] {d : Derivation R A Ω}
    (c : ModuleConnection d M) (f : Module.Dual A M) (m : M) :
    lTensorHomToHomLTensor (.id A) M Ω A (c.dual.leftForm f) m =
      d (f m) ⊗ₜ[A] (1 : A) - f.lTensor Ω (c.leftForm m) := by
  rw [dual_def, lTensorHomToHomLTensor_leftForm_hom, leftForm_moduleConnection]

/-- The left form of a quotient connection commutes with the quotient map `N.mkQ`. -/
theorem leftForm_quotient_mk {R A Ω M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [AddCommGroup M] [Module A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (N : Submodule A M)
    (hN : ∀ m ∈ N, N.mkQ.rTensor Ω (c m) = 0) (m : M) :
    (c.quotient N hN).leftForm (N.mkQ m) = N.mkQ.lTensor Ω (c.leftForm m) :=
  (isHorizontal_iff_leftForm c (c.quotient N hN) N.mkQ).mp (isHorizontal_mkQ c N hN) m

/-- The left form of a restricted connection commutes with the submodule inclusion `P.subtype`. -/
theorem leftForm_restrict {R A Ω M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [AddCommMonoid M] [Module A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (P : Submodule A M)
    (hinj : Function.Injective (P.subtype.rTensor Ω))
    (hP : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω)) (m : P) :
    P.subtype.lTensor Ω ((c.restrict P hinj hP).leftForm m) = c.leftForm m.val :=
  ((isHorizontal_iff_leftForm (c.restrict P hinj hP) c P.subtype).mp
    (isHorizontal_subtype_restrict hinj hP) m).symm

end TauCeti.ModuleConnection
