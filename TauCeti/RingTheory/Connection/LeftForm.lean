/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.DeRham

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Connections with the forms on the left

`TauCeti.ModuleConnection` writes a connection as `∇ : M → M ⊗ Ω`, with the forms on the right.
Much of the literature writes `∇ : M → Ω ⊗ M` with `∇ (a m) = da ⊗ m + a ∇ m`, extended to forms
by `∇ (ξ ⊗ m) = dξ ⊗ m + involute ξ ∧ ∇ m` (so `dξ ⊗ m + (-1) ^ n ξ ∧ ∇ m` for `ξ` of degree `n`).
Exchanging the tensor factors identifies the two conventions, including the sign and the curvature.
A map `f` is horizontal if and only if `∇ (f m) = (1 ⊗ f) (∇ m)`
(`TauCeti.ModuleConnection.isHorizontal_iff_leftForm`), a section is horizontal iff
`c.leftForm m = 0` (`TauCeti.ModuleConnection.leftForm_eq_zero_iff`), and two connections coincide
iff their left forms agree (`TauCeti.ModuleConnection.eq_iff_leftForm`).

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (1.0).
-/

public section

open TensorProduct CliffordAlgebra

namespace TauCeti.ModuleConnection

section Semiring

variable {R A Ω M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid Ω]
  [Module A Ω] [Module R Ω] [AddCommMonoid M] [Module A M] {d : Derivation R A Ω}

/-- A connection written with the forms on the left, `M → Ω ⊗ M`. -/
def leftForm (c : ModuleConnection d M) : M →+ Ω ⊗[A] M :=
  (TensorProduct.comm A M Ω).toAddMonoidHom.comp c.toAddMonoidHom

@[simp]
theorem leftForm_apply (c : ModuleConnection d M) (m : M) :
    c.leftForm m = TensorProduct.comm A M Ω (c m) := (rfl)

/-- A section is horizontal iff its left form vanishes: `c.leftForm m = 0 ↔ c m = 0`. -/
theorem leftForm_eq_zero_iff (c : ModuleConnection d M) (m : M) :
    c.leftForm m = 0 ↔ c m = 0 := by
  rw [leftForm_apply, EmbeddingLike.map_eq_zero_iff]

/-- Two connections are equal iff their left forms agree. -/
theorem eq_iff_leftForm (c₁ c₂ : ModuleConnection d M) :
    c₁ = c₂ ↔ c₁.leftForm = c₂.leftForm := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ModuleConnection.ext fun m ↦ ?_⟩
  exact (TensorProduct.comm A M Ω).injective (congrArg (fun f ↦ f m) h)

/-- The left form of a connection twisted by `θ` is `c.leftForm m + comm (θ m)`. -/
theorem leftForm_addLinearMap (c : ModuleConnection d M) (θ : M →ₗ[A] M ⊗[A] Ω) (m : M) :
    (c.addLinearMap θ).leftForm m = c.leftForm m + TensorProduct.comm A M Ω (θ m) := by
  simp [leftForm_apply]

/-- The Leibniz rule with the forms on the left: `∇ (a m) = da ⊗ m + a ∇ m`. -/
theorem leftForm_smul (c : ModuleConnection d M) (a : A) (m : M) :
    c.leftForm (a • m) = d a ⊗ₜ m + a • c.leftForm m := by
  simp [c.leibniz, add_comm]

/-- A map is horizontal if and only if it commutes with the left forms of the connections. -/
theorem isHorizontal_iff_leftForm {N : Type*} [AddCommMonoid N] [Module A N]
    (c : ModuleConnection d M) (c' : ModuleConnection d N) (f : M →ₗ[A] N) :
    c.IsHorizontal c' f ↔ ∀ m, c'.leftForm (f m) = f.lTensor Ω (c.leftForm m) := by
  simp only [isHorizontal_iff, leftForm_apply, LinearMap.lTensor_comm,
    EmbeddingLike.apply_eq_iff_eq]

/-- A connection written with the forms on the left, as an `R`-linear map `M →ₗ[R] Ω ⊗[A] M`. -/
def leftFormLinearMap [Module R M] [IsScalarTower R A M] [IsScalarTower R A Ω]
    (c : ModuleConnection d M) : M →ₗ[R] Ω ⊗[A] M :=
  (TensorProduct.comm A M Ω).toLinearMap.restrictScalars R ∘ₗ c.toLinearMap

@[simp]
theorem leftFormLinearMap_apply [Module R M] [IsScalarTower R A M] [IsScalarTower R A Ω]
    (c : ModuleConnection d M) (m : M) :
    c.leftFormLinearMap m = c.leftForm m := by
  simp [leftFormLinearMap]

/-- The left form of a connection is `R`-linear. -/
theorem leftForm_smul_of_tower [Module R M] [IsScalarTower R A M] [IsScalarTower R A Ω]
    (c : ModuleConnection d M) (r : R) (m : M) :
    c.leftForm (r • m) = r • c.leftForm m := by
  simpa only [leftFormLinearMap_apply] using c.leftFormLinearMap.map_smul r m

/-- Connections are the additive maps `M → Ω ⊗ M` that satisfy the left Leibniz rule. -/
def equivLeftForm : ModuleConnection d M ≃
    {f : M →+ Ω ⊗[A] M // ∀ (a : A) (m : M), f (a • m) = d a ⊗ₜ m + a • f m} where
  toFun c := ⟨c.leftForm, c.leftForm_smul⟩
  invFun f :=
    { toAddMonoidHom := (TensorProduct.comm A Ω M).toAddMonoidHom.comp f.val
      leibniz' := fun a m ↦ by simp [f.property, add_comm] }
  left_inv c := ModuleConnection.ext fun m ↦ (TensorProduct.comm A M Ω).symm_apply_apply (c m)
  right_inv f := Subtype.ext <| AddMonoidHom.ext fun m ↦
    (TensorProduct.comm A Ω M).symm_apply_apply (f.val m)

@[simp]
theorem coe_equivLeftForm (c : ModuleConnection d M) : (equivLeftForm c).val = c.leftForm := (rfl)

@[simp]
theorem equivLeftForm_symm_apply
    (f : {f : M →+ Ω ⊗[A] M // ∀ (a : A) (m : M), f (a • m) = d a ⊗ₜ m + a • f m}) (m : M) :
    (equivLeftForm (d := d)).symm f m = TensorProduct.comm A Ω M (f.val m) := (rfl)

end Semiring

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup Ω] [Module A Ω]
  [Module R Ω] [IsScalarTower R A Ω] [AddCommGroup M] [Module A M] [Module R M]
  [IsScalarTower R A M] {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-- **The exterior extension with the forms on the left**:
`∇ (ξ ⊗ m) = D ξ ⊗ m + involute ξ ∧ ∇ m`. -/
theorem comm_extDeriv_tmul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M)
    (ξ : ExteriorAlgebra A Ω) :
    TensorProduct.comm A M _ (c.extDeriv hD (m ⊗ₜ ξ)) = D ξ ⊗ₜ m +
      (LinearMap.mulLeft A (involute (Q := (0 : QuadraticForm A Ω)) ξ) ∘ₗ
        ExteriorAlgebra.ι A).rTensor M (c.leftForm m) := by
  rw [extDeriv_tmul, map_add, comm_tmul, add_comm, leftForm_apply]
  congr 1
  induction c m using TensorProduct.inductionOn with
  | tmul x ω =>
    simp [_root_.ExteriorAlgebra.ι_mul_eq_involute_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The exterior extension with the forms on the left** on homogeneous forms: for `ξ` of degree
`n`, `∇ (ξ ⊗ m) = D ξ ⊗ m + (-1) ^ n ξ ∧ ∇ m`. -/
theorem comm_extDeriv_tmul_of_mem_exteriorPower (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    {n : ℕ} {ξ : ExteriorAlgebra A Ω} (hξ : ξ ∈ ⋀[A]^n Ω) (m : M) :
    TensorProduct.comm A M _ (c.extDeriv hD (m ⊗ₜ ξ)) = D ξ ⊗ₜ m + (-1 : A) ^ n •
      (LinearMap.mulLeft A ξ ∘ₗ ExteriorAlgebra.ι A).rTensor M (c.leftForm m) := by
  rw [comm_extDeriv_tmul, TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hξ]
  congr 1
  have h : LinearMap.mulLeft A ((-1 : A) ^ n • ξ) ∘ₗ ExteriorAlgebra.ι A =
      (-1 : A) ^ n • (LinearMap.mulLeft A ξ ∘ₗ ExteriorAlgebra.ι A) := by
    ext ω
    simp
  rw [h, LinearMap.rTensor_smul, LinearMap.smul_apply]

/-- **The curvature with the forms on the left**: `∇ (∇ (ξ ⊗ m)) = ξ ∧ K m`. -/
theorem comm_extDeriv_extDeriv_tmul (c : ModuleConnection d M) (hD : d.IsExtDeriv D) (m : M)
    (ξ : ExteriorAlgebra A Ω) :
    TensorProduct.comm A M _ (c.extDeriv hD (c.extDeriv hD (m ⊗ₜ ξ))) =
      (LinearMap.mulLeft A ξ).rTensor M (TensorProduct.comm A M _ (c.curvature hD m)) := by
  obtain ⟨z, hz⟩ := c.curvature_mem_range_lTensor_exteriorPower hD m
  rw [extDeriv_extDeriv_tmul, ← hz]; clear hz
  induction z using TensorProduct.inductionOn with
  | tmul x κ =>
    have h : (κ : ExteriorAlgebra A Ω) * ξ = ξ * κ :=
      (Subalgebra.mem_center_iff.1
        (TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even κ.property even_two) ξ).symm
    simp [h]
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti.ModuleConnection
