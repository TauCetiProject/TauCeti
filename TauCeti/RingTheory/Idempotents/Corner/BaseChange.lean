/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of idempotent corners

For an idempotent `e` of an `R`-algebra `A` and a commutative `R`-algebra `S`, scalar extension
identifies `S ⊗[R] eAe` with the corner of `S ⊗[R] A` cut out by `1 ⊗ e`.
The comparison sends `s ⊗ a` to `s ⊗ a.val`. No centrality or flatness is required:
compression onto a corner splits its inclusion as an `R`-linear map, and the splitting
survives tensoring.

The main declaration is `IsIdempotentElem.baseChangeCornerAlgEquiv`. This allows coefficient
changes for algebras defined as idempotent blocks to be inherited from an ambient algebra.
For two possibly different idempotents, `AlgEquiv.baseChangeCornerSubmoduleEquiv` gives the
linear comparison for `eAf` along any chosen scalar-extension equivalence of ambient algebras.
-/

public section

noncomputable section

open scoped TensorProduct

namespace AlgEquiv

open TauCeti


variable {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra S B]

private theorem baseChange_cornerSubmodule_map (E : S ⊗[R] A ≃ₐ[S] B) (e f : A) :
    ((cornerSubmodule R e f).baseChange S).map E.toLinearEquiv.toLinearMap =
      cornerSubmodule S (E (1 ⊗ₜ[R] e)) (E (1 ⊗ₜ[R] f)) := by
  rw [cornerSubmodule_def, ← LinearMap.range_baseChange,
    cornerSubmodule_def, ← LinearMap.range_comp]
  have h : E.toLinearEquiv.toLinearMap ∘ₗ (LinearMap.mulLeftRight R (e, f)).baseChange S =
      LinearMap.mulLeftRight S (E (1 ⊗ₜ[R] e), E (1 ⊗ₜ[R] f)) ∘ₗ
        E.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_one_tmul
    intro a
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.mulLeftRight_apply,
      LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearEquiv_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [h, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

private theorem baseChange_cornerSubmodule_subtype_injective {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Function.Injective ((cornerSubmodule R e f).subtype.lTensor S) := by
  rw [← LinearMap.baseChange_eq_lTensor]
  let project := (LinearMap.mulLeftRight R (e, f)).codRestrict (cornerSubmodule R e f)
    (fun x ↦ by
      rw [LinearMap.mulLeftRight_apply]
      exact mul_mul_mem_cornerSubmodule R e f x)
  have h : project ∘ₗ (cornerSubmodule R e f).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    apply Subtype.ext
    change (project ((cornerSubmodule R e f).subtype x) : A) = (x : A)
    dsimp only [project]
    rw [LinearMap.codRestrict_apply, LinearMap.mulLeftRight_apply, Submodule.subtype_apply]
    exact (mem_cornerSubmodule_iff R he hf).mp x.property
  exact (LinearMap.baseChange_leftInverse h).injective

/-- Along an ambient scalar-extension equivalence, extending the two-sided corner `eAf`
gives the corner between the images of the two idempotents. -/
def baseChangeCornerSubmoduleEquiv (E : S ⊗[R] A ≃ₐ[S] B) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    S ⊗[R] cornerSubmodule R e f ≃ₗ[S]
      cornerSubmodule S (E (1 ⊗ₜ[R] e)) (E (1 ⊗ₜ[R] f)) :=
  (cornerSubmodule R e f).baseChangeEquivOfInjective
      (baseChange_cornerSubmodule_subtype_injective he hf) ≪≫ₗ
    E.toLinearEquiv.ofSubmodules _ _ (baseChange_cornerSubmodule_map E e f)

/-- The corner comparison is induced by tensoring the inclusion into the ambient algebra. -/
theorem coe_baseChangeCornerSubmoduleEquiv_apply (E : S ⊗[R] A ≃ₐ[S] B) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (x : S ⊗[R] cornerSubmodule R e f) :
    (E.baseChangeCornerSubmoduleEquiv he hf x : B) =
      E ((cornerSubmodule R e f).subtype.baseChange S x) := by
  rw [baseChangeCornerSubmoduleEquiv, LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply,
    AlgEquiv.toLinearEquiv_apply, Submodule.baseChangeEquivOfInjective_apply,
    Submodule.toBaseChange]
  let inclusion := (cornerSubmodule R e f).subtype.baseChange S
  change E ((inclusion.range.subtype ∘ₗ inclusion.rangeRestrict) x) = E (inclusion x)
  rw [LinearMap.subtype_comp_rangeRestrict]

/-- On pure tensors, the comparison applies the ambient equivalence after including the corner. -/
@[simp]
theorem coe_baseChangeCornerSubmoduleEquiv_tmul (E : S ⊗[R] A ≃ₐ[S] B) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (s : S) (a : cornerSubmodule R e f) :
    (E.baseChangeCornerSubmoduleEquiv he hf (s ⊗ₜ[R] a) : B) = E (s ⊗ₜ[R] (a : A)) := by
  rw [coe_baseChangeCornerSubmoduleEquiv_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply]

/-- Including the inverse corner comparison into the ambient tensor gives the ambient inverse. -/
@[simp]
theorem subtype_baseChangeCornerSubmoduleEquiv_symm_apply (E : S ⊗[R] A ≃ₐ[S] B) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (y : cornerSubmodule S (E (1 ⊗ₜ[R] e)) (E (1 ⊗ₜ[R] f))) :
    (cornerSubmodule R e f).subtype.baseChange S ((E.baseChangeCornerSubmoduleEquiv he hf).symm y) =
      E.symm (y : B) := by
  apply E.injective
  rw [← coe_baseChangeCornerSubmoduleEquiv_apply E he hf, LinearEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

end AlgEquiv

namespace IsIdempotentElem

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {e : A} (he : IsIdempotentElem e) (S : Type*) [CommSemiring S] [Algebra R S]

private def tensorCornerLinearEquiv : S ⊗[R] he.Corner ≃ₗ[S]
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner :=
  (he.cornerLinearEquivCornerSubmodule (R := R)).baseChange R S _ _ ≪≫ₗ
    (AlgEquiv.refl : S ⊗[R] A ≃ₐ[S] S ⊗[R] A).baseChangeCornerSubmoduleEquiv he he ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      rw [AlgEquiv.coe_refl, id_eq, Algebra.TensorProduct.includeRight_apply]) ≪≫ₗ
    (cornerLinearEquivCornerSubmodule (R := S)
      (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S)))).symm

private theorem tensorCornerLinearEquiv_val (x : S ⊗[R] he.Corner) :
    (he.tensorCornerLinearEquiv S x).val = (he.cornerValLinearMap (R := R)).baseChange S x := by
  rw [tensorCornerLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, val_cornerLinearEquivCornerSubmodule_symm_apply,
    LinearEquiv.coe_ofEq_apply, AlgEquiv.coe_baseChangeCornerSubmoduleEquiv_apply,
    AlgEquiv.coe_refl, id_eq]
  change ((TauCeti.cornerSubmodule R e e).subtype.baseChange S)
    ((he.cornerLinearEquivCornerSubmodule (R := R)).toLinearMap.baseChange S x) = _
  have h : (TauCeti.cornerSubmodule R e e).subtype ∘ₗ
      (he.cornerLinearEquivCornerSubmodule (R := R)).toLinearMap = he.cornerValLinearMap := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
      coe_cornerLinearEquivCornerSubmodule_apply, cornerValLinearMap_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]

private theorem tensorCornerVal_compress (x : S ⊗[R] A) :
    (he.cornerValLinearMap (R := R)).baseChange S ((he.compressLinearMap (R := R)).baseChange S x) =
      (1 ⊗ₜ[R] e) * x * (1 ⊗ₜ[R] e) := by
  have h : (he.cornerValLinearMap (R := R)).baseChange S ∘ₗ
      (he.compressLinearMap (R := R)).baseChange S =
      LinearMap.mulLeftRight S ((1 : S) ⊗ₜ[R] e, (1 : S) ⊗ₜ[R] e) :=
    TensorProduct.AlgebraTensorModule.ext fun s a ↦ by
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, cornerValLinearMap_apply,
        compressLinearMap_apply, val_compress, LinearMap.mulLeftRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact LinearMap.congr_fun h x

/-- Scalar extension commutes with idempotent corners, without centrality or flatness
hypotheses. The forward map is induced by the inclusion of the corner in the ambient algebra. -/
def baseChangeCornerAlgEquiv : S ⊗[R] he.Corner ≃ₐ[S]
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (C := (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner)
    (he.tensorCornerLinearEquiv S)
    (by
      intro s t a b
      apply Subtype.ext
      simp only [Corner.val_mul, tensorCornerLinearEquiv_val, LinearMap.baseChange_tmul,
        cornerValLinearMap_apply, Algebra.TensorProduct.tmul_mul_tmul])
    (by
      apply Subtype.ext
      rw [tensorCornerLinearEquiv_val, LinearMap.baseChange_tmul, cornerValLinearMap_apply,
        Corner.val_one, Corner.val_one, Algebra.TensorProduct.includeRight_apply])

/-- In the ambient algebra, the corner comparison is the scalar extension of the inclusion. -/
@[simp]
theorem val_baseChangeCornerAlgEquiv_apply (x : S ⊗[R] he.Corner) :
    (he.baseChangeCornerAlgEquiv S x).val = (he.cornerValLinearMap (R := R)).baseChange S x := by
  exact he.tensorCornerLinearEquiv_val S x

/-- On pure tensors the corner comparison is the inclusion on the right factor. -/
theorem val_baseChangeCornerAlgEquiv_tmul (s : S) (a : he.Corner) :
    (he.baseChangeCornerAlgEquiv S (s ⊗ₜ[R] a)).val = s ⊗ₜ[R] a.val := by
  rw [val_baseChangeCornerAlgEquiv_apply, LinearMap.baseChange_tmul, cornerValLinearMap_apply]

/-- The inverse corner comparison is the scalar extension of compression, applied in the
ambient algebra. -/
@[simp]
theorem baseChangeCornerAlgEquiv_symm_apply
    (x : (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner) :
    (he.baseChangeCornerAlgEquiv S).symm x =
      (he.compressLinearMap (R := R)).baseChange S x.val := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [val_baseChangeCornerAlgEquiv_apply, tensorCornerVal_compress,
    ← Algebra.TensorProduct.includeRight_apply,
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).mul_corner_val,
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).corner_val_mul]

/-- The corner comparison sends the tensor of a compression to the compression of the
tensor. -/
@[simp]
theorem baseChangeCornerAlgEquiv_tmul_compress (s : S) (a : A) :
    he.baseChangeCornerAlgEquiv S (s ⊗ₜ[R] he.compress a) =
      (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).compress (s ⊗ₜ[R] a) := by
  apply Subtype.ext
  rw [val_baseChangeCornerAlgEquiv_tmul, val_compress, val_compress,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The inverse corner comparison sends compression of an ambient tensor to scalar-extended
compression. -/
-- Simplify before includeRight_apply normalizes the compression's idempotent.
@[simp↓ 1100]
theorem baseChangeCornerAlgEquiv_symm_compress (x : S ⊗[R] A) :
    (he.baseChangeCornerAlgEquiv S).symm
        ((he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).compress x) =
      (he.compressLinearMap (R := R)).baseChange S x := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [val_baseChangeCornerAlgEquiv_apply, tensorCornerVal_compress, val_compress,
    Algebra.TensorProduct.includeRight_apply]

/-- The inverse corner comparison sends a compressed pure tensor to the tensor of its
compression. -/
@[simp↓ 1200]
theorem baseChangeCornerAlgEquiv_symm_compress_tmul (s : S) (a : A) :
    (he.baseChangeCornerAlgEquiv S).symm
        ((he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).compress
          (s ⊗ₜ[R] a)) = s ⊗ₜ[R] he.compress a := by
  rw [AlgEquiv.symm_apply_eq, baseChangeCornerAlgEquiv_tmul_compress]

end IsIdempotentElem
