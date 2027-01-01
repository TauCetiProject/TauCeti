/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Contraction
public import TauCeti.RingTheory.Connection.DeRham
public import TauCeti.RingTheory.Connection.Evaluation
public import TauCeti.RingTheory.Connection.Flat

import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor products of module connections

Let `d : A → Ω` be a derivation and let `∇` and `∇'` be connections on `A`-modules `M` and `N`.
The tensor product `M ⊗[A] N` carries the connection

`∇ (m ⊗ n) = ∇m ⊗ n + m ⊗ ∇'n`

(`TauCeti.ModuleConnection.tensor`). It is well defined because both `(a • m) ⊗ n` and
`m ⊗ (a • n)` are sent to `a • ∇(m ⊗ n) + (m ⊗ n) ⊗ d a`.

Given an exterior derivative `D` on `⋀Ω` extending `d`, the curvature of the tensor product is
`K (m ⊗ n) = K m ⊗ n + m ⊗ K' n` (`TauCeti.ModuleConnection.curvature_tensor_tmul`): the two mixed
terms, `∇m ∧ ∇'n` taken in either order, cancel because one-forms anticommute. In particular the
tensor product of integrable connections is integrable
(`TauCeti.ModuleConnection.IsIntegrable.tensor`), so the de Rham complex of `M ⊗ N` is defined
whenever those of `M` and `N` are.

The construction is functorial for horizontal maps (`TauCeti.ModuleConnection.IsHorizontal.map`),
and the symmetry, associativity and unit isomorphisms of the tensor product are horizontal, the
unit being `A` with the connection `d`. These are the structure maps of the symmetric monoidal
structure on modules with connection.

## Main definitions

* `TauCeti.ModuleConnection.tensor c c'`: the tensor product connection on `M ⊗[A] N`.

## Main results

* `TauCeti.ModuleConnection.eq_tensor_iff`: `tensor` is characterized by its values on pure
  tensors, and `TauCeti.ModuleConnection.isHorizontal_iff_tmul` tests horizontality of a map out
  of `M ⊗[A] N` on pure tensors; `TauCeti.ModuleConnection.isIntegrable_iff_tmul` does the same
  for integrability.
* `TauCeti.ModuleConnection.contract_tensor_tmul`: contraction against a functional on the
  one-forms differentiates pure tensors by the Leibniz rule, and
  `TauCeti.ModuleConnection.evalDerivation_tensor_tmul` is the resulting Leibniz rule for the
  covariant derivative along a derivation.
* `TauCeti.ModuleConnection.curvature_tensor_tmul`: the curvature of the tensor product is
  `K ⊗ 1 + 1 ⊗ K'`.
* `TauCeti.ModuleConnection.IsIntegrable.tensor`: the tensor product of integrable connections is
  integrable.
* `TauCeti.ModuleConnection.IsHorizontal.map`: tensor products of horizontal maps are horizontal,
  and `TauCeti.ModuleConnection.IsSemilinearHorizontal.map` is the statement for semilinear maps.
* `TauCeti.ModuleConnection.isHorizontal_tensor_comm`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_assoc`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_lid`,
  `TauCeti.ModuleConnection.isHorizontal_tensor_rid`: the canonical isomorphisms of the tensor
  product are horizontal.
* `TauCeti.ModuleConnection.IsFlat.tensor`: the tensor product of flat connections is flat.

The bilinear Leibniz test `TauCeti.ModuleConnection.isHorizontal_lift_iff`
characterizes horizontal pairings without choosing generators.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  §1.1. <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

section Semiring

variable {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  {M N P M' N' : Type*} [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
  [AddCommMonoid P] [Module A P] [AddCommMonoid M'] [Module A M'] [AddCommMonoid N'] [Module A N']

/-- The value `∇m ⊗ n + m ⊗ ∇'n` of the tensor product connection on `m ⊗ n`. -/
private def tensorPair (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    M →+ N →+ (M ⊗[A] N) ⊗[A] Ω where
  toFun m :=
    { toFun := fun n ↦
        ((TensorProduct.mk A M N).flip n).rTensor Ω (c m) +
          (TensorProduct.mk A M N m).rTensor Ω (c' n)
      map_zero' := by simp
      map_add' := fun n n' ↦ by
        simp only [map_add, LinearMap.rTensor_add, LinearMap.add_apply]
        abel }
  map_zero' := by ext; simp
  map_add' m m' := by
    ext n
    simp only [map_add, LinearMap.rTensor_add, LinearMap.add_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, add_apply]
    abel

private theorem tensorPair_apply (c : ModuleConnection d M) (c' : ModuleConnection d N) (m : M)
    (n : N) :
    tensorPair c c' m n =
      ((TensorProduct.mk A M N).flip n).rTensor Ω (c m) +
        (TensorProduct.mk A M N m).rTensor Ω (c' n) :=
  (rfl)

/-- `tensorPair` is balanced over `A`: both sides differ from `a • (∇m ⊗ n + m ⊗ ∇'n)` by
`(m ⊗ n) ⊗ d a`. -/
private theorem tensorPair_smul (c : ModuleConnection d M) (c' : ModuleConnection d N) (a : A)
    (m : M) (n : N) : tensorPair c c' (a • m) n = tensorPair c c' m (a • n) := by
  simp only [tensorPair_apply, leibniz, map_add, LinearMap.map_smul, LinearMap.rTensor_smul,
    LinearMap.smul_apply, LinearMap.rTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
  abel

/-- The *tensor product* of connections `∇` on `M` and `∇'` on `N`, the connection on
`M ⊗[A] N` with `∇ (m ⊗ n) = ∇m ⊗ n + m ⊗ ∇'n` (`TauCeti.ModuleConnection.tensor_tmul`). -/
def tensor (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    ModuleConnection d (M ⊗[A] N) where
  toAddMonoidHom := liftAddHom (tensorPair c c') (tensorPair_smul c c')
  leibniz' a z := by
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      rw [smul_tmul', liftAddHom_tmul, liftAddHom_tmul, tensorPair_apply, tensorPair_apply]
      simp only [leibniz, map_add, LinearMap.map_smul, LinearMap.rTensor_smul, LinearMap.smul_apply,
        LinearMap.rTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, smul_add]
      abel
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy, add_tmul]
      abel

/-- The tensor product connection on `m ⊗ n` is `∇m ⊗ n + m ⊗ ∇'n`. -/
@[simp]
theorem tensor_tmul (c : ModuleConnection d M) (c' : ModuleConnection d N) (m : M) (n : N) :
    c.tensor c' (m ⊗ₜ n) =
      ((TensorProduct.mk A M N).flip n).rTensor Ω (c m) +
        (TensorProduct.mk A M N m).rTensor Ω (c' n) :=
  (liftAddHom_tmul _ (tensorPair_smul c c') m n).trans (tensorPair_apply c c' m n)

/-- Two connections on `M ⊗[A] N` agree if they agree on pure tensors. -/
theorem ext_tmul {c₁ c₂ : ModuleConnection d (M ⊗[A] N)}
    (h : ∀ (m : M) (n : N), c₁ (m ⊗ₜ n) = c₂ (m ⊗ₜ n)) : c₁ = c₂ := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul m n => exact h m n
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The characteristic property of the tensor product connection. -/
theorem eq_tensor_iff (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (c'' : ModuleConnection d (M ⊗[A] N)) :
    c'' = c.tensor c' ↔ ∀ (m : M) (n : N), c'' (m ⊗ₜ n) =
      ((TensorProduct.mk A M N).flip n).rTensor Ω (c m) +
        (TensorProduct.mk A M N m).rTensor Ω (c' n) := by
  refine ⟨fun h m n ↦ h ▸ tensor_tmul c c' m n, fun h ↦ ext_tmul fun m n ↦ ?_⟩
  rw [h, tensor_tmul]

/-- Horizontality of a map out of `M ⊗[A] N` can be tested on pure tensors. -/
theorem isHorizontal_iff_tmul (c₁ : ModuleConnection d (M ⊗[A] N)) (c₂ : ModuleConnection d P)
    (f : M ⊗[A] N →ₗ[A] P) :
    c₁.IsHorizontal c₂ f ↔ ∀ (m : M) (n : N), c₂ (f (m ⊗ₜ n)) = f.rTensor Ω (c₁ (m ⊗ₜ n)) := by
  rw [isHorizontal_iff]
  refine ⟨fun h m n ↦ h _, fun h z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul m n => exact h m n
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Horizontal maps -/

/-- A bilinear pairing induces a horizontal map on the tensor product exactly
when its two partial maps satisfy the connection Leibniz rule together. -/
theorem isHorizontal_lift_iff (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (c'' : ModuleConnection d P) (B : M →ₗ[A] N →ₗ[A] P) :
    (c.tensor c').IsHorizontal c'' (TensorProduct.lift B) ↔
      ∀ m n, c'' (B m n) = (B.flip n).rTensor Ω (c m) + (B m).rTensor Ω (c' n) := by
  rw [isHorizontal_iff_tmul]
  refine forall_congr' fun m ↦ forall_congr' fun n ↦ ?_
  have h₁ : TensorProduct.lift B ∘ₗ (TensorProduct.mk A M N).flip n = B.flip n := by
    ext x
    simp
  have h₂ : TensorProduct.lift B ∘ₗ TensorProduct.mk A M N m = B m := by
    ext y
    simp
  simp only [TensorProduct.lift.tmul, tensor_tmul, map_add, ← LinearMap.rTensor_comp_apply, h₁, h₂]

section Semilinear

variable {S B Ω' Q Q' : Type*} [CommSemiring S] [CommSemiring B] [Algebra S B]
  [AddCommMonoid Ω'] [Module B Ω'] [Module S Ω'] {d' : Derivation S B Ω'} {g : A →+* B}
  [AddCommMonoid Q] [Module B Q] [AddCommMonoid Q'] [Module B Q']

/-- **Functoriality of the tensor product connection**: the tensor product of two semilinear maps
that are horizontal along the same map of one-forms is horizontal along this map. -/
theorem IsSemilinearHorizontal.map {c₁ : ModuleConnection d M} {c₁' : ModuleConnection d' Q}
    {c₂ : ModuleConnection d N} {c₂' : ModuleConnection d' Q'} {φ : Ω →ₛₗ[g] Ω'}
    {f : M →ₛₗ[g] Q} {h : N →ₛₗ[g] Q'} (hf : c₁.IsSemilinearHorizontal c₁' φ f)
    (hh : c₂.IsSemilinearHorizontal c₂' φ h) :
    (c₁.tensor c₂).IsSemilinearHorizontal (c₁'.tensor c₂') φ (TensorProduct.map f h) := by
  refine (isSemilinearHorizontal_iff _ _ _ _).2 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul m n =>
    have h₁ (x : M ⊗[A] Ω) : ((TensorProduct.mk B Q Q').flip (h n)).rTensor Ω'
        (TensorProduct.map f φ x) = TensorProduct.map (TensorProduct.map f h) φ
          (((TensorProduct.mk A M N).flip n).rTensor Ω x) := by
      induction x using TensorProduct.inductionOn with
      | tmul m ω => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    have h₂ (x : N ⊗[A] Ω) : (TensorProduct.mk B Q Q' (f m)).rTensor Ω'
        (TensorProduct.map h φ x) = TensorProduct.map (TensorProduct.map f h) φ
          ((TensorProduct.mk A M N m).rTensor Ω x) := by
      induction x using TensorProduct.inductionOn with
      | tmul n ω => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [TensorProduct.map_tmul, tensor_tmul, tensor_tmul,
      (isSemilinearHorizontal_iff _ _ _ _).mp hf m, (isSemilinearHorizontal_iff _ _ _ _).mp hh n,
      map_add, h₁, h₂]
  | add x y hx hy => simp only [map_add, hx, hy]

end Semilinear

/-- The tensor product of horizontal maps is horizontal. -/
theorem IsHorizontal.map {c₁ : ModuleConnection d M} {c₁' : ModuleConnection d M'}
    {c₂ : ModuleConnection d N} {c₂' : ModuleConnection d N'} {f : M →ₗ[A] M'} {g : N →ₗ[A] N'}
    (hf : c₁.IsHorizontal c₁' f) (hg : c₂.IsHorizontal c₂' g) :
    (c₁.tensor c₂).IsHorizontal (c₁'.tensor c₂') (TensorProduct.map f g) :=
  (isSemilinearHorizontal_id_iff _ _ _).mp <|
    ((isSemilinearHorizontal_id_iff _ _ _).mpr hf).map
      ((isSemilinearHorizontal_id_iff _ _ _).mpr hg)

/-- The symmetry `M ⊗ N ≃ N ⊗ M` is horizontal for the tensor product connections. -/
theorem isHorizontal_tensor_comm (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    (c.tensor c').IsHorizontal (c'.tensor c) (TensorProduct.comm A M N).toLinearMap := by
  refine (isHorizontal_iff_tmul _ _ _).2 fun m n ↦ ?_
  have h₁ : (TensorProduct.comm A M N).toLinearMap ∘ₗ (TensorProduct.mk A M N).flip n =
      TensorProduct.mk A N M n := by ext; simp
  have h₂ : (TensorProduct.comm A M N).toLinearMap ∘ₗ TensorProduct.mk A M N m =
      (TensorProduct.mk A N M).flip m := by ext; simp
  rw [LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, tensor_tmul, tensor_tmul, map_add]
  simp only [← LinearMap.rTensor_comp_apply, h₁, h₂]
  rw [add_comm]

/-- The associativity `(M ⊗ N) ⊗ P ≃ M ⊗ (N ⊗ P)` is horizontal for the tensor product
connections. -/
theorem isHorizontal_tensor_assoc (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (c'' : ModuleConnection d P) :
    ((c.tensor c').tensor c'').IsHorizontal (c.tensor (c'.tensor c''))
      (TensorProduct.assoc A M N P).toLinearMap := by
  refine (isHorizontal_iff_tmul _ _ _).2 fun x p ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    have h₁ : (TensorProduct.assoc A M N P).toLinearMap ∘ₗ
        ((TensorProduct.mk A (M ⊗[A] N) P).flip p ∘ₗ (TensorProduct.mk A M N).flip n) =
        (TensorProduct.mk A M (N ⊗[A] P)).flip (n ⊗ₜ p) := by ext; simp
    have h₂ : (TensorProduct.assoc A M N P).toLinearMap ∘ₗ
        ((TensorProduct.mk A (M ⊗[A] N) P).flip p ∘ₗ TensorProduct.mk A M N m) =
        TensorProduct.mk A M (N ⊗[A] P) m ∘ₗ (TensorProduct.mk A N P).flip p := by ext; simp
    have h₃ : (TensorProduct.assoc A M N P).toLinearMap ∘ₗ
        TensorProduct.mk A (M ⊗[A] N) P (m ⊗ₜ n) =
        TensorProduct.mk A M (N ⊗[A] P) m ∘ₗ TensorProduct.mk A N P n := by ext; simp
    rw [LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, tensor_tmul, tensor_tmul,
      tensor_tmul, tensor_tmul]
    simp only [map_add, ← LinearMap.rTensor_comp_apply, h₁, h₂, h₃, add_assoc]
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]

/-- The left unit `A ⊗ M ≃ M` is horizontal, `A` carrying the connection `d`. -/
theorem isHorizontal_tensor_lid (c : ModuleConnection d M) :
    (d.moduleConnection.tensor c).IsHorizontal c (TensorProduct.lid A M).toLinearMap := by
  refine (isHorizontal_iff_tmul _ _ _).2 fun a m ↦ ?_
  have h : TensorProduct.lid A M ∘ₗ TensorProduct.mk A A M a = a • LinearMap.id := by
    ext; simp
  rw [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, tensor_tmul, leibniz, map_add]
  simp only [← LinearMap.rTensor_comp_apply, h]
  simp [add_comm]

/-- The right unit `M ⊗ A ≃ M` is horizontal, `A` carrying the connection `d`. -/
theorem isHorizontal_tensor_rid (c : ModuleConnection d M) :
    (c.tensor d.moduleConnection).IsHorizontal c (TensorProduct.rid A M).toLinearMap := by
  refine (isHorizontal_iff_tmul _ _ _).2 fun m a ↦ ?_
  have h : TensorProduct.rid A M ∘ₗ (TensorProduct.mk A M A).flip a = a • LinearMap.id := by
    ext; simp
  rw [LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, tensor_tmul, leibniz, map_add]
  simp only [← LinearMap.rTensor_comp_apply, h]
  simp

end Semiring

/-! ### Contraction -/

section Contraction

variable {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  {M N : Type*} [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Contracting the tensor product connection against a functional `φ` on the one-forms obeys
the Leibniz rule: `∇_φ (m ⊗ n) = ∇_φ m ⊗ n + m ⊗ ∇'_φ n`. -/
@[simp]
theorem contract_tensor_tmul (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (φ : Ω →ₗ[A] A) (m : M) (n : N) :
    (c.tensor c').contract φ (m ⊗ₜ n) = c.contract φ m ⊗ₜ n + m ⊗ₜ c'.contract φ n := by
  simp [contract_apply, LinearMap.tensorComponent_rTensor]

end Contraction

section EvalDerivation

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The covariant derivative of the tensor product connection along `D` obeys the Leibniz rule:
`∇_D (m ⊗ n) = ∇_D m ⊗ n + m ⊗ ∇'_D n`. -/
@[simp]
theorem evalDerivation_tensor_tmul (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) (m : M)
    (n : N) :
    (c.tensor c').evalDerivation D (m ⊗ₜ n) =
      c.evalDerivation D m ⊗ₜ n + m ⊗ₜ c'.evalDerivation D n := by
  simp only [evalDerivation_eq_contract, contract_tensor_tmul]

end EvalDerivation

/-! ### Curvature -/

section Ring

variable {R A Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]
  {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
  {M N : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The product `ω ∧ η` of an `M`-valued and an `N`-valued one-form, an `M ⊗ N`-valued two-form:
on pure tensors, `(m ⊗ ω, n ⊗ η) ↦ (m ⊗ n) ⊗ (ω ∧ η)`. -/
private def wedge (x : M ⊗[A] Ω) (y : N ⊗[A] Ω) : (M ⊗[A] N) ⊗[A] ExteriorAlgebra A Ω :=
  ((LinearMap.mul' A (ExteriorAlgebra A Ω)).comp
      (TensorProduct.map (ExteriorAlgebra.ι A) (ExteriorAlgebra.ι A))).lTensor (M ⊗[A] N)
    (TensorProduct.tensorTensorTensorComm A M Ω N Ω (x ⊗ₜ y))

private theorem wedge_tmul (m : M) (ω : Ω) (n : N) (η : Ω) :
    wedge (m ⊗ₜ ω) (n ⊗ₜ η) =
      (m ⊗ₜ n) ⊗ₜ (ExteriorAlgebra.ι A ω * ExteriorAlgebra.ι A η) := by
  simp [wedge]

/-- Wedging `ι.lTensor ((m ⊗ ·).rTensor y)` on the right with a one-form `ω` gives `-(m ⊗ ω) ∧ y`,
since one-forms anticommute. -/
private theorem mulRight_ι_lTensor_rTensor_mk (m : M) (ω : Ω) (y : N ⊗[A] Ω) :
    (LinearMap.mulRight A (ExteriorAlgebra.ι A ω)).lTensor (M ⊗[A] N)
        ((ExteriorAlgebra.ι A).lTensor (M ⊗[A] N)
          ((TensorProduct.mk A M N m).rTensor Ω y)) = -wedge (m ⊗ₜ ω) y := by
  induction y using TensorProduct.inductionOn with
  | tmul n η =>
    rw [wedge_tmul, ← tmul_neg, neg_eq_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap η ω)]
    simp
  | add x y hx hy => simp only [map_add, hx, hy, wedge, tmul_add, neg_add]

/-- Wedging `ι.lTensor ((· ⊗ n).rTensor x)` on the right with a one-form `η` gives
`x ∧ (n ⊗ η)`. -/
private theorem mulRight_ι_lTensor_rTensor_flip_mk (n : N) (η : Ω) (x : M ⊗[A] Ω) :
    (LinearMap.mulRight A (ExteriorAlgebra.ι A η)).lTensor (M ⊗[A] N)
        ((ExteriorAlgebra.ι A).lTensor (M ⊗[A] N)
          (((TensorProduct.mk A M N).flip n).rTensor Ω x)) = wedge x (n ⊗ₜ η) := by
  induction x using TensorProduct.inductionOn with
  | tmul m ω => simp [wedge_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, wedge, add_tmul]

omit [Module R N] [IsScalarTower R A N] in
/-- The exterior derivative of the tensor product connection on `x ⊗ n`, for an `M`-valued
one-form `x`, is `d∇x ⊗ n - x ∧ ∇'n`. -/
private theorem extDeriv_tensor_rTensor_flip_mk (c : ModuleConnection d M)
    (c' : ModuleConnection d N) (hD : d.IsExtDeriv D) (n : N) (x : M ⊗[A] Ω) :
    (c.tensor c').extDeriv hD ((ExteriorAlgebra.ι A).lTensor (M ⊗[A] N)
        (((TensorProduct.mk A M N).flip n).rTensor Ω x)) =
      ((TensorProduct.mk A M N).flip n).rTensor (ExteriorAlgebra A Ω)
          (c.extDeriv hD ((ExteriorAlgebra.ι A).lTensor M x)) - wedge x (c' n) := by
  induction x using TensorProduct.inductionOn with
  | tmul m ω =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, extDeriv_tmul, tensor_tmul,
      map_add, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [mulRight_ι_lTensor_rTensor_mk]
    simp only [LinearMap.lTensor_rTensor_comm]
    abel
  | add x y hx hy => simp only [map_add, hx, hy, wedge, add_tmul]; abel

/-- The exterior derivative of the tensor product connection on `m ⊗ y`, for an `N`-valued
one-form `y`, is `m ⊗ d∇'y + ∇m ∧ y`. -/
private theorem extDeriv_tensor_rTensor_mk (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D) (m : M) (y : N ⊗[A] Ω) :
    (c.tensor c').extDeriv hD ((ExteriorAlgebra.ι A).lTensor (M ⊗[A] N)
        ((TensorProduct.mk A M N m).rTensor Ω y)) =
      (TensorProduct.mk A M N m).rTensor (ExteriorAlgebra A Ω)
          (c'.extDeriv hD ((ExteriorAlgebra.ι A).lTensor N y)) + wedge (c m) y := by
  induction y using TensorProduct.inductionOn with
  | tmul n η =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, extDeriv_tmul, tensor_tmul,
      map_add, TensorProduct.mk_apply]
    rw [mulRight_ι_lTensor_rTensor_flip_mk]
    simp only [LinearMap.lTensor_rTensor_comm]
    abel
  | add x y hx hy => simp only [map_add, hx, hy, wedge, tmul_add]; abel

/-- **The curvature of a tensor product connection** is `K ⊗ 1 + 1 ⊗ K'`:
`K (m ⊗ n) = K m ⊗ n + m ⊗ K' n`. -/
@[simp]
theorem curvature_tensor_tmul (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (hD : d.IsExtDeriv D) (m : M) (n : N) :
    (c.tensor c').curvature hD (m ⊗ₜ n) =
      ((TensorProduct.mk A M N).flip n).rTensor (ExteriorAlgebra A Ω) (c.curvature hD m) +
        (TensorProduct.mk A M N m).rTensor (ExteriorAlgebra A Ω) (c'.curvature hD n) := by
  -- The mixed terms `-∇m ∧ ∇'n` and `∇m ∧ ∇'n` of the two summands cancel.
  rw [curvature_apply, tensor_tmul, map_add, map_add, extDeriv_tensor_rTensor_flip_mk,
    extDeriv_tensor_rTensor_mk, curvature_apply, curvature_apply]
  abel

omit [Module R N] [IsScalarTower R A N] in
/-- Integrability of a connection on `M ⊗[A] N` can be tested on pure tensors. -/
theorem isIntegrable_iff_tmul (c : ModuleConnection d (M ⊗[A] N)) (hD : d.IsExtDeriv D) :
    c.IsIntegrable hD ↔ ∀ (m : M) (n : N), c.curvature hD (m ⊗ₜ n) = 0 := by
  rw [isIntegrable_iff]
  refine ⟨fun h m n ↦ h _, fun h z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul m n => exact h m n
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The tensor product of integrable connections is integrable. -/
theorem IsIntegrable.tensor {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {hD : d.IsExtDeriv D} (hc : c.IsIntegrable hD) (hc' : c'.IsIntegrable hD) :
    (c.tensor c').IsIntegrable hD := by
  rw [isIntegrable_iff] at hc hc'
  exact (isIntegrable_iff_tmul _ hD).2 fun m n ↦ by simp [curvature_tensor_tmul, hc, hc']

end Ring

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
