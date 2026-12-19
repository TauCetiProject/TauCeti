/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat

/-!
# Tensor product of connections

For a derivation `d : Derivation R A Ω` and connections `c₁ : ModuleConnection d M` and
`c₂ : ModuleConnection d N`, the **tensor product connection**
`c₁.tensor c₂ : ModuleConnection d (M ⊗[A] N)` is characterized on pure tensors by
`(c₁.tensor c₂) (m ⊗ₜ n) = rightComm A M Ω N (c₁ m ⊗ₜ n) + (assoc A M N Ω).symm (m ⊗ₜ c₂ n)`.

We also prove that the symmetric monoidal structure maps on `A`-modules (`TensorProduct.map`,
`TensorProduct.comm`, `TensorProduct.assoc`, `TensorProduct.lid`, `TensorProduct.rid`) are
horizontal, compute the directional covariant derivative `evalDerivation` on pure tensors, and
show that the tensor product of flat connections is flat.

## Main definitions

* `TauCeti.ModuleConnection.tensor`: tensor product connection on `M ⊗[A] N`.

## Main results

* `TauCeti.ModuleConnection.tensor_tmul`: formula on pure tensors `m ⊗ₜ[A] n`.
* `TauCeti.ModuleConnection.IsHorizontal.tensor_map`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_comm`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_assoc`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_lid`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_rid`: horizontality of the symmetric monoidal
  structure maps.
* `TauCeti.ModuleConnection.evalDerivation_tensor_tmul`: directional covariant derivative on pure
  tensors: `∇_D(m ⊗ n) = ∇_D(m) ⊗ n + m ⊗ ∇_D(n)`.
* `TauCeti.ModuleConnection.IsFlat.tensor`: the tensor product of flat connections is flat.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §1.
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section Tensor

variable {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
  [AddCommMonoid M] [Module A M]
  [AddCommMonoid N] [Module A N]

private noncomputable def tensorBil {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) : M →+ (N →+ (M ⊗[A] N) ⊗[A] Ω) where
  toFun m :=
    { toFun := fun n ↦
        TensorProduct.rightComm A M Ω N (c₁ m ⊗ₜ[A] n) +
          (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n)
      map_zero' := by simp
      map_add' := fun n₁ n₂ ↦ by
        simp only [tmul_add, map_add]
        exact add_add_add_comm _ _ _ _ }
  map_zero' := by
    ext n
    simp
  map_add' m₁ m₂ := by
    ext n
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, map_add, add_tmul]
    exact add_add_add_comm _ _ _ _

private theorem tensorBil_apply {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) (m : M) (n : N) :
    tensorBil c₁ c₂ m n =
      TensorProduct.rightComm A M Ω N (c₁ m ⊗ₜ[A] n) +
        (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n) :=
  rfl

private theorem tensorBil_smul {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) (a : A) (m : M) (n : N) :
    tensorBil c₁ c₂ (a • m) n = tensorBil c₁ c₂ m (a • n) := by
  simp only [tensorBil_apply, c₁.leibniz, c₂.leibniz, add_tmul, tmul_add, map_add,
    smul_tmul, TensorProduct.rightComm_tmul, TensorProduct.assoc_symm_tmul]
  rw [add_assoc, add_comm ((m ⊗ₜ[A] n) ⊗ₜ[A] d a)]

/-- The **tensor product connection** `c₁.tensor c₂` on `M ⊗[A] N`. -/
noncomputable def tensor {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) : ModuleConnection d (M ⊗[A] N) where
  toAddMonoidHom := TensorProduct.liftAddHom (tensorBil c₁ c₂) (tensorBil_smul c₁ c₂)
  leibniz' a x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      rw [smul_tmul', TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul,
        tensorBil_apply, tensorBil_apply, c₁.leibniz, add_tmul, map_add, ← smul_tmul',
        ← smul_tmul', map_smul, map_smul, TensorProduct.rightComm_tmul, smul_add]
      exact add_right_comm _ _ _
    | add x y ihx ihy =>
      rw [smul_add, map_add, ihx, ihy, map_add, smul_add, add_tmul]
      exact add_add_add_comm _ _ _ _

/-- Evaluation of `c₁.tensor c₂` on a pure tensor `m ⊗ₜ[A] n`. -/
@[simp]
theorem tensor_tmul {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) (m : M) (n : N) :
    (c₁.tensor c₂) (m ⊗ₜ[A] n) =
      TensorProduct.rightComm A M Ω N (c₁ m ⊗ₜ[A] n) +
        (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n) :=
  TensorProduct.liftAddHom_tmul (tensorBil c₁ c₂) (tensorBil_smul c₁ c₂) m n

/-- Tensor products of horizontal maps are horizontal. -/
theorem IsHorizontal.tensor_map {M' N' : Type*} [AddCommMonoid M'] [Module A M']
    [AddCommMonoid N'] [Module A N'] {d : Derivation R A Ω}
    {c₁ : ModuleConnection d M} {c₁' : ModuleConnection d M'}
    {c₂ : ModuleConnection d N} {c₂' : ModuleConnection d N'}
    {f : M →ₗ[A] M'} {g : N →ₗ[A] N'}
    (hf : c₁.IsHorizontal c₁' f) (hg : c₂.IsHorizontal c₂' g) :
    (c₁.tensor c₂).IsHorizontal (c₁'.tensor c₂') (TensorProduct.map f g) := by
  rw [isHorizontal_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    rw [TensorProduct.map_tmul, tensor_tmul, tensor_tmul, map_add,
      (isHorizontal_iff _ _ _).mp hf m, (isHorizontal_iff _ _ _).mp hg n]
    congr 1
    · induction c₁ m using TensorProduct.inductionOn with
      | tmul m₁ ω => simp
      | add u v ihu ihv => simp only [add_tmul, map_add, ihu, ihv]
    · induction c₂ n using TensorProduct.inductionOn with
      | tmul n₁ ω => simp
      | add u v ihu ihv => simp only [tmul_add, map_add, ihu, ihv]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- The braiding `TensorProduct.comm A M N` is horizontal for the tensor product connection. -/
theorem isHorizontal_tensor_comm {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) :
    (c₁.tensor c₂).IsHorizontal (c₂.tensor c₁) (TensorProduct.comm A M N).toLinearMap := by
  rw [isHorizontal_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    simp only [LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, tensor_tmul, map_add]
    rw [add_comm]
    congr 1
    · induction c₁ m using TensorProduct.inductionOn with
      | tmul m₁ ω => simp
      | add u v ihu ihv => simp only [add_tmul, tmul_add, map_add, ihu, ihv]
    · induction c₂ n using TensorProduct.inductionOn with
      | tmul n₁ ω => simp
      | add u v ihu ihv => simp only [add_tmul, tmul_add, map_add, ihu, ihv]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- The associator `TensorProduct.assoc A M N P` is horizontal for the tensor product
connection. -/
theorem isHorizontal_tensor_assoc {P : Type*} [AddCommMonoid P] [Module A P]
    {d : Derivation R A Ω} (c₁ : ModuleConnection d M) (c₂ : ModuleConnection d N)
    (c₃ : ModuleConnection d P) :
    ((c₁.tensor c₂).tensor c₃).IsHorizontal (c₁.tensor (c₂.tensor c₃))
      (TensorProduct.assoc A M N P).toLinearMap := by
  rw [isHorizontal_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul mn p =>
    induction mn using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, tensor_tmul,
        add_tmul, tmul_add, map_add]
      rw [add_assoc]
      congr 1
      · induction c₁ m using TensorProduct.inductionOn with
        | tmul m₁ ω => simp
        | add u v ihu ihv => simp only [add_tmul, map_add, ihu, ihv]
      · congr 1
        · induction c₂ n using TensorProduct.inductionOn with
          | tmul n₁ ω => simp
          | add u v ihu ihv => simp only [tmul_add, add_tmul, map_add, ihu, ihv]
        · induction c₃ p using TensorProduct.inductionOn with
          | tmul p₁ ω => simp
          | add u v ihu ihv => simp only [tmul_add, map_add, ihu, ihv]
    | add u v ihu ihv => simp only [add_tmul, map_add, ihu, ihv]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- The left unitor `TensorProduct.lid A M` is horizontal for `d.moduleConnection.tensor c`. -/
theorem isHorizontal_tensor_lid {d : Derivation R A Ω} (c : ModuleConnection d M) :
    (d.moduleConnection.tensor c).IsHorizontal c (TensorProduct.lid A M).toLinearMap := by
  rw [isHorizontal_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    simp only [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, tensor_tmul,
      Derivation.moduleConnection_apply, TensorProduct.rightComm_tmul, map_add, c.leibniz]
    rw [add_comm]
    congr 1
    · simp
    · induction c m using TensorProduct.inductionOn with
      | tmul m₁ ω => simp [smul_tmul']
      | add u v ihu ihv => simp only [tmul_add, map_add, smul_add, ihu, ihv]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- The right unitor `TensorProduct.rid A M` is horizontal for `c.tensor d.moduleConnection`. -/
theorem isHorizontal_tensor_rid {d : Derivation R A Ω} (c : ModuleConnection d M) :
    (c.tensor d.moduleConnection).IsHorizontal c (TensorProduct.rid A M).toLinearMap := by
  rw [isHorizontal_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul m a =>
    simp only [LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, tensor_tmul,
      Derivation.moduleConnection_apply, TensorProduct.assoc_symm_tmul, map_add, c.leibniz]
    congr 1
    · induction c m using TensorProduct.inductionOn with
      | tmul m₁ ω => simp [smul_tmul']
      | add u v ihu ihv => simp only [add_tmul, map_add, smul_add, ihu, ihv]
    · simp
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

end Tensor

section Eval

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Directional covariant derivative of `c₁.tensor c₂` on a pure tensor `m ⊗ₜ[A] n`:
`∇_D (m ⊗ n) = ∇_D(m) ⊗ n + m ⊗ ∇_D(n)`. -/
@[simp]
theorem evalDerivation_tensor_tmul (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) (m : M) (n : N) :
    (c₁.tensor c₂).evalDerivation D (m ⊗ₜ[A] n) =
      c₁.evalDerivation D m ⊗ₜ[A] n + m ⊗ₜ[A] c₂.evalDerivation D n := by
  rw [evalDerivation_apply, evalDerivation_apply, evalDerivation_apply, tensor_tmul, map_add,
    map_add]
  congr 1
  · induction c₁ m using TensorProduct.inductionOn with
    | tmul m' ω => simp [smul_tmul']
    | add u v ihu ihv => simp only [add_tmul, map_add, ihu, ihv]
  · induction c₂ n using TensorProduct.inductionOn with
    | tmul n' ω => simp [tmul_smul]
    | add u v ihu ihv => simp only [tmul_add, map_add, ihu, ihv]

end Eval

section Flat

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The tensor product of two flat connections is flat. -/
theorem IsFlat.tensor {c₁ : ModuleConnection (KaehlerDifferential.D R A) M}
    {c₂ : ModuleConnection (KaehlerDifferential.D R A) N}
    (h₁ : c₁.IsFlat) (h₂ : c₂.IsFlat) : (c₁.tensor c₂).IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    have hm := LinearMap.congr_fun (h₁.evalDerivation_lie D E) m
    have hn := LinearMap.congr_fun (h₂.evalDerivation_lie D E) n
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp] at hm hn ⊢
    simp only [evalDerivation_tensor_tmul, map_add, hm, hn, sub_tmul, tmul_sub]
    abel
  | add x y ihx ihy =>
    simp only [map_add, ihx, ihy]

end Flat

end TauCeti.ModuleConnection
