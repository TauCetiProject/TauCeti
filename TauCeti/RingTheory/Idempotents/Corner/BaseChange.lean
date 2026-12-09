/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of idempotent corners

For an idempotent `e` of an `R`-algebra `A` and a commutative `R`-algebra `S`, scalar extension
identifies `S ⊗[R] eAe` with the corner of `S ⊗[R] A` cut out by `1 ⊗ e`.
The comparison sends `s ⊗ a` to `s ⊗ a.val`. No centrality or flatness is required:
compression onto a corner splits its inclusion as an `R`-linear map, and the splitting
survives tensoring.

The main declaration is `IsIdempotentElem.baseChangeCornerAlgEquiv`. This allows coefficient
changes for algebras defined as idempotent blocks to be inherited from an ambient algebra.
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
      simp only [Corner.val_mul, tensorCornerLinearMap_val, tensorCornerVal_tmul,
        Algebra.TensorProduct.tmul_mul_tmul])
    (by
      rw [LinearEquiv.coe_ofLinearMap]
      apply Subtype.ext
      rw [tensorCornerLinearMap_val]
      simp only [tensorCornerVal_tmul, Corner.val_one,
        Algebra.TensorProduct.includeRight_apply])

/-- In the ambient algebra, the corner comparison is the scalar extension of the inclusion. -/
@[simp]
theorem val_baseChangeCornerAlgEquiv_apply (x : S ⊗[R] he.Corner) :
    (he.baseChangeCornerAlgEquiv S x).val = (he.cornerValLinearMap (R := R)).baseChange S x := by
  rw [baseChangeCornerAlgEquiv, Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply,
    LinearEquiv.coe_ofLinearMap, tensorCornerLinearMap_val, tensorCornerVal]

/-- On pure tensors the corner comparison is the inclusion on the right factor. -/
-- Simplify before the corner projection is normalized to a subtype coercion.
@[simp↓ 1100]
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
  rw [val_baseChangeCornerAlgEquiv_tmul, val_compress, val_compress]
  simp only [Algebra.TensorProduct.includeRight_apply,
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

variable {B : Type*} [Semiring B] [Algebra S B] {e' : B} (he' : IsIdempotentElem e')
  (f : S ⊗[R] A ≃ₐ[S] B) (h : f (1 ⊗ₜ[R] e) = e')

/-- Scalar extension of a corner, transported along an ambient algebra equivalence
that preserves the distinguished idempotent. -/
def baseChangeCornerAlgEquivOfAlgEquiv : S ⊗[R] he.Corner ≃ₐ[S] he'.Corner :=
  (he.baseChangeCornerAlgEquiv S).trans
    (cornerAlgEquiv _ he' f (by simpa only [Algebra.TensorProduct.includeRight_apply] using h))

/-- The transported corner comparison agrees with the ambient equivalence after inclusion. -/
@[simp]
theorem val_baseChangeCornerAlgEquivOfAlgEquiv_apply (x : S ⊗[R] he.Corner) :
    (he.baseChangeCornerAlgEquivOfAlgEquiv S he' f h x).val =
      f ((he.cornerValLinearMap (R := R)).baseChange S x) := by
  simp only [baseChangeCornerAlgEquivOfAlgEquiv, AlgEquiv.trans_apply,
    val_cornerAlgEquiv_apply, val_baseChangeCornerAlgEquiv_apply]

/-- The inverse transported comparison applies the ambient inverse and then compression. -/
@[simp]
theorem baseChangeCornerAlgEquivOfAlgEquiv_symm_apply (x : he'.Corner) :
    (he.baseChangeCornerAlgEquivOfAlgEquiv S he' f h).symm x =
      (he.compressLinearMap (R := R)).baseChange S (f.symm x.val) := by
  simp only [baseChangeCornerAlgEquivOfAlgEquiv, AlgEquiv.symm_trans_apply,
    baseChangeCornerAlgEquiv_symm_apply, val_cornerAlgEquiv_symm_apply]

/-- On pure tensors, the transported corner comparison applies the ambient equivalence. -/
@[simp↓ 1100]
theorem val_baseChangeCornerAlgEquivOfAlgEquiv_tmul (s : S) (a : he.Corner) :
    (he.baseChangeCornerAlgEquivOfAlgEquiv S he' f h (s ⊗ₜ[R] a)).val =
      f (s ⊗ₜ[R] a.val) := by
  simp only [val_baseChangeCornerAlgEquivOfAlgEquiv_apply, LinearMap.baseChange_tmul,
    cornerValLinearMap_apply]

/-- The transported corner comparison commutes with compression of pure tensors. -/
@[simp]
theorem baseChangeCornerAlgEquivOfAlgEquiv_tmul_compress (s : S) (a : A) :
    he.baseChangeCornerAlgEquivOfAlgEquiv S he' f h (s ⊗ₜ[R] he.compress a) =
      he'.compress (f (s ⊗ₜ[R] a)) := by
  simp only [baseChangeCornerAlgEquivOfAlgEquiv, AlgEquiv.trans_apply,
    baseChangeCornerAlgEquiv_tmul_compress, cornerAlgEquiv_compress]

/-- The inverse transported comparison evaluates on compression of an ambient image. -/
theorem baseChangeCornerAlgEquivOfAlgEquiv_symm_compress (x : S ⊗[R] A) :
    (he.baseChangeCornerAlgEquivOfAlgEquiv S he' f h).symm (he'.compress (f x)) =
      (he.compressLinearMap (R := R)).baseChange S x := by
  rw [baseChangeCornerAlgEquivOfAlgEquiv_symm_apply, val_compress]
  simp only [← h, ← map_mul, AlgEquiv.symm_apply_apply]
  have hx := he.baseChangeCornerAlgEquiv_symm_compress S x
  rw [baseChangeCornerAlgEquiv_symm_apply, val_compress,
    Algebra.TensorProduct.includeRight_apply] at hx
  exact hx

end IsIdempotentElem
