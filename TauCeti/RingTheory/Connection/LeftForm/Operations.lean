/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Evaluation
public import TauCeti.RingTheory.Connection.Hom
public import TauCeti.RingTheory.Connection.LeftForm

/-!
# Operations on connections with the forms on the left

`TauCeti.ModuleConnection.leftForm` writes a connection as `∇ : M → Ω ⊗ M`. This file gives the
unit connection, horizontal maps, covariant derivatives, tensor products and Hom in this convention.

## Main results

* `TauCeti.ModuleConnection.isHorizontal_iff_leftForm`: horizontality is `∇ (f m) = (1 ⊗ f) (∇ m)`.
* `TauCeti.ModuleConnection.leftForm_tensor_tmul`:
  `∇ (m ⊗ n) = ∇ m ⊗ n + τ (m ⊗ ∇ n)`, where `τ` exchanges `M` and `Ω`.
* `TauCeti.ModuleConnection.contract_eq_lid_rTensor_leftForm`,
  `TauCeti.ModuleConnection.evalDerivation_eq_lid_rTensor_leftForm`: contraction and covariant
  derivative expressed via `leftForm`.
* `TauCeti.ModuleConnection.lTensorHomToHomLTensor_leftForm_hom`:
  `(∇ φ) (m) = ∇ (φ m) - (1 ⊗ φ) (∇ m)`.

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

/-- The unit connection with the forms on the left: `∇ a = da ⊗ 1`. -/
theorem leftForm_moduleConnection (a : A) : d.moduleConnection.leftForm a = d a ⊗ₜ[A] (1 : A) := by
  simp

/-- A map is horizontal if and only if it commutes with the left forms of the connections. -/
theorem isHorizontal_iff_leftForm (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (f : M →ₗ[A] N) :
    c.IsHorizontal c' f ↔ ∀ m, c'.leftForm (f m) = f.lTensor Ω (c.leftForm m) := by
  simp only [isHorizontal_iff, leftForm_apply, LinearMap.lTensor_comm,
    EmbeddingLike.apply_eq_iff_eq]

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

/-- The covariant derivative along `D` contracts the left form of the connection with `D`. -/
theorem evalDerivation_eq_lid_rTensor_leftForm {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A) (m : M) :
    c.evalDerivation D m =
      TensorProduct.lid A M (D.liftKaehlerDifferential.rTensor M (c.leftForm m)) := by
  rw [evalDerivation_eq_contract, contract_eq_lid_rTensor_leftForm]

/-- **The Hom connection with the forms on the left**: `(∇ φ) (m) = ∇ (φ m) - (1 ⊗ φ) (∇ m)`. -/
theorem lTensorHomToHomLTensor_leftForm_hom {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommGroup Ω] [Module A Ω] [Module R Ω] [AddCommMonoid M] [Module A M]
    [AddCommGroup N] [Module A N] [Module.Projective A M] [Module.Finite A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (c' : ModuleConnection d N) (φ : M →ₗ[A] N)
    (m : M) :
    lTensorHomToHomLTensor (.id A) M Ω N ((c.hom c').leftForm φ) m =
      c'.leftForm (φ m) - φ.lTensor Ω (c.leftForm m) := by
  have h (z : (M →ₗ[A] N) ⊗[A] Ω) :
      lTensorHomToHomLTensor (.id A) M Ω N (TensorProduct.comm A _ Ω z) m =
        TensorProduct.comm A N Ω (rTensorHomToHomRTensor (.id A) M N Ω z m) := by
    induction z using TensorProduct.inductionOn with
    | tmul f ω => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [leftForm_apply, h, rTensorHomToHomRTensor_hom, map_sub, leftForm_apply, leftForm_apply,
    LinearMap.lTensor_comm]

end TauCeti.ModuleConnection
