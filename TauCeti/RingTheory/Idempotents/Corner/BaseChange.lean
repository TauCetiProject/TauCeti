/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Scalar extension of idempotent corners

For an idempotent `e` of an `R`-algebra `A` and a commutative `R`-algebra `S`, scalar extension
identifies `S ⊗[R] eAe` with the corner of `S ⊗[R] A` cut out by `1 ⊗ e`.
The comparison sends `s ⊗ a` to `s ⊗ a.val`. No centrality or flatness is required:
compression onto a corner splits its inclusion as an `R`-linear map, and the splitting
survives tensoring.

The main declaration is `IsIdempotentElem.baseChangeCornerAlgEquiv`. This allows coefficient
changes for algebras defined as idempotent blocks to be inherited from an ambient algebra.
For two possibly different idempotents, `TauCeti.baseChangeCornerSubmoduleEquiv` gives the
linear comparison for `eAf` along any chosen scalar-extension equivalence of ambient algebras.
-/

public section

noncomputable section

open scoped TensorProduct

namespace IsIdempotentElem

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {e : A} (he : IsIdempotentElem e) (S : Type*) [CommSemiring S] [Algebra R S]

private def tensorCornerVal : S ⊗[R] he.Corner →ₗ[S] S ⊗[R] A :=
  he.cornerValLinearMap (R := R).baseChange S

private theorem tensorCornerVal_tmul (s : S) (a : he.Corner) :
    he.tensorCornerVal S (s ⊗ₜ[R] a) = s ⊗ₜ[R] a.val := by
  simp only [tensorCornerVal, LinearMap.baseChange_tmul, cornerValLinearMap_apply]

private theorem tensorCornerVal_mem (x : S ⊗[R] he.Corner) :
    he.tensorCornerVal S x ∈
      NonUnitalSubsemiring.corner ((Algebra.TensorProduct.includeRight (R := R) (A := S)) e) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [tensorCornerVal_tmul]
    exact ⟨s ⊗ₜ[R] a.val, by
      simp [Algebra.TensorProduct.tmul_mul_tmul, he.mul_corner_val, he.corner_val_mul]⟩
  | add x y hx hy => simpa only [map_add] using add_mem hx hy

private def tensorCornerLinearMap : S ⊗[R] he.Corner →ₗ[S]
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner :=
  (cornerLinearEquivCornerSubmodule (R := S)
      (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S)))).symm.toLinearMap.comp
    ((he.tensorCornerVal S).codRestrict _ fun x ↦ by
      exact (Set.ext_iff.mp (coe_corner_eq_cornerSubmodule (R := S) _) _).mp
        (he.tensorCornerVal_mem S x))

private theorem tensorCornerLinearMap_val (x : S ⊗[R] he.Corner) :
    (he.tensorCornerLinearMap S x).val = he.tensorCornerVal S x := by
  simp only [tensorCornerLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    val_cornerLinearEquivCornerSubmodule_symm_apply, LinearMap.codRestrict_apply]

private def tensorCornerInverse :
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner →ₗ[S]
      S ⊗[R] he.Corner :=
  (he.compressLinearMap (R := R).baseChange S).comp
    ((he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).cornerValLinearMap (R := S))

private theorem tensorCornerInverse_apply
    (x : (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner) :
    he.tensorCornerInverse S x = (he.compressLinearMap (R := R)).baseChange S x.val := by
  rw [tensorCornerInverse, LinearMap.comp_apply, cornerValLinearMap_apply]

private theorem tensorCornerInverse_left :
    he.tensorCornerInverse S ∘ₗ he.tensorCornerLinearMap (R := R) S = LinearMap.id := by
  calc
    _ = (he.compressLinearMap (R := R)).baseChange S ∘ₗ
        (he.cornerValLinearMap (R := R)).baseChange S := LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, tensorCornerInverse_apply, tensorCornerLinearMap_val,
        tensorCornerVal, LinearMap.comp_apply]
    _ = _ := by
      rw [← LinearMap.baseChange_comp, compressLinearMap_comp_cornerValLinearMap,
        LinearMap.baseChange_id]

private theorem tensorCornerVal_compress (x : S ⊗[R] A) :
    he.tensorCornerVal S (he.compressLinearMap (R := R).baseChange S x) =
      (1 ⊗ₜ[R] e) * x * (1 ⊗ₜ[R] e) := by
  have h : he.tensorCornerVal S ∘ₗ he.compressLinearMap (R := R).baseChange S =
      LinearMap.mulLeftRight S ((1 : S) ⊗ₜ[R] e, (1 : S) ⊗ₜ[R] e) :=
    TensorProduct.AlgebraTensorModule.ext fun s a ↦ by
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, tensorCornerVal_tmul,
        compressLinearMap_apply, val_compress, LinearMap.mulLeftRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact LinearMap.congr_fun h x

private theorem tensorCornerInverse_right :
    he.tensorCornerLinearMap S ∘ₗ he.tensorCornerInverse (R := R) S = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [LinearMap.comp_apply, tensorCornerLinearMap_val, tensorCornerInverse_apply,
      tensorCornerVal_compress, ← Algebra.TensorProduct.includeRight_apply,
      (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).mul_corner_val,
      (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).corner_val_mul,
      LinearMap.id_apply]

/-- Scalar extension commutes with idempotent corners, without centrality or flatness
hypotheses. The forward map is induced by the inclusion of the corner in the ambient algebra. -/
def baseChangeCornerAlgEquiv : S ⊗[R] he.Corner ≃ₐ[S]
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (C := (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner)
    (LinearEquiv.ofLinearMap (he.tensorCornerLinearMap S) (he.tensorCornerInverse S)
      (he.tensorCornerInverse_right S) (he.tensorCornerInverse_left S))
    (by
      intro s t a b
      simp only [LinearEquiv.coe_ofLinearMap]
      apply Subtype.ext
      rw [Corner.val_mul, tensorCornerLinearMap_val, tensorCornerLinearMap_val,
        tensorCornerLinearMap_val, tensorCornerVal_tmul, tensorCornerVal_tmul,
        tensorCornerVal_tmul, Corner.val_mul, Algebra.TensorProduct.tmul_mul_tmul])
    (by
      rw [LinearEquiv.coe_ofLinearMap]
      apply Subtype.ext
      rw [tensorCornerLinearMap_val, tensorCornerVal_tmul, Corner.val_one, Corner.val_one,
        Algebra.TensorProduct.includeRight_apply])

/-- In the ambient algebra, the corner comparison is the scalar extension of the inclusion. -/
@[simp]
theorem val_baseChangeCornerAlgEquiv_apply (x : S ⊗[R] he.Corner) :
    (he.baseChangeCornerAlgEquiv S x).val = (he.cornerValLinearMap (R := R)).baseChange S x := by
  rw [baseChangeCornerAlgEquiv, Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply,
    LinearEquiv.coe_ofLinearMap, tensorCornerLinearMap_val, tensorCornerVal]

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
  rw [AlgEquiv.symm_apply_eq, baseChangeCornerAlgEquiv,
    Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply,
    LinearEquiv.coe_ofLinearMap, ← tensorCornerInverse_apply]
  exact (LinearMap.congr_fun (he.tensorCornerInverse_right S) x).symm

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
  rw [val_baseChangeCornerAlgEquiv_apply, ← tensorCornerVal, tensorCornerVal_compress,
    val_compress, Algebra.TensorProduct.includeRight_apply]

/-- The inverse corner comparison sends a compressed pure tensor to the tensor of its
compression. -/
@[simp↓ 1200]
theorem baseChangeCornerAlgEquiv_symm_compress_tmul (s : S) (a : A) :
    (he.baseChangeCornerAlgEquiv S).symm
        ((he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).compress
          (s ⊗ₜ[R] a)) = s ⊗ₜ[R] he.compress a := by
  rw [AlgEquiv.symm_apply_eq, baseChangeCornerAlgEquiv_tmul_compress]

end IsIdempotentElem

namespace TauCeti

variable {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra S B]

private theorem baseChange_cornerSubmodule_map (E : S ⊗[R] A ≃ₐ[S] B) (e f : A) :
    ((cornerSubmodule R e f).subtype.baseChange S).range.map E.toLinearEquiv.toLinearMap =
      cornerSubmodule S (E (1 ⊗ₜ[R] e)) (E (1 ⊗ₜ[R] f)) := by
  rw [← Submodule.baseChange, cornerSubmodule_def, ← LinearMap.range_baseChange,
    cornerSubmodule_def, ← LinearMap.range_comp]
  have h : E.toLinearEquiv.toLinearMap ∘ₗ (LinearMap.mulLeftRight R (e, f)).baseChange S =
      LinearMap.mulLeftRight S (E (1 ⊗ₜ[R] e), E (1 ⊗ₜ[R] f)) ∘ₗ
        E.toLinearEquiv.toLinearMap := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.mulLeftRight_apply,
        AlgEquiv.toLinearEquiv_apply, LinearEquiv.coe_toLinearMap, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

private theorem baseChange_cornerSubmodule_subtype_injective {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Function.Injective (((cornerSubmodule R e f).subtype).baseChange S) := by
  let project := (LinearMap.mulLeftRight R (e, f)).codRestrict (cornerSubmodule R e f)
    (mul_mul_mem_cornerSubmodule R e f)
  have h : project ∘ₗ (cornerSubmodule R e f).subtype = LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext ((mem_cornerSubmodule_iff R he hf).mp x.property)
  have hs :
      project.baseChange S ∘ₗ (cornerSubmodule R e f).subtype.baseChange S = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective (LinearMap.congr_fun hs)

/-- Along an ambient scalar-extension equivalence, extending the two-sided corner `eAf`
gives the corner between the images of the two idempotents. -/
def baseChangeCornerSubmoduleEquiv (E : S ⊗[R] A ≃ₐ[S] B) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    S ⊗[R] cornerSubmodule R e f ≃ₗ[S]
      cornerSubmodule S (E (1 ⊗ₜ[R] e)) (E (1 ⊗ₜ[R] f)) :=
  LinearEquiv.ofInjective ((cornerSubmodule R e f).subtype.baseChange S)
      (baseChange_cornerSubmodule_subtype_injective he hf) ≪≫ₗ
    E.toLinearEquiv.ofSubmodules _ _ (baseChange_cornerSubmodule_map E e f)

/-- On pure tensors, the comparison applies the ambient equivalence after including the corner. -/
@[simp]
theorem coe_baseChangeCornerSubmoduleEquiv_tmul (E : S ⊗[R] A ≃ₐ[S] B) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (s : S) (a : cornerSubmodule R e f) :
    (baseChangeCornerSubmoduleEquiv E he hf (s ⊗ₜ[R] a) : B) = E (s ⊗ₜ[R] (a : A)) := by
  rw [baseChangeCornerSubmoduleEquiv, LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply,
    LinearEquiv.ofInjective_apply, LinearMap.baseChange_tmul]
  rfl

end TauCeti
