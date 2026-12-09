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
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner where
  toFun x := ⟨he.tensorCornerVal S x, he.tensorCornerVal_mem S x⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private theorem tensorCornerLinearMap_val (x : S ⊗[R] he.Corner) :
    (he.tensorCornerLinearMap S x).val = he.tensorCornerVal S x := (rfl)

private theorem tensorCornerVal_mul (x y : S ⊗[R] he.Corner) :
    he.tensorCornerVal S (x * y) = he.tensorCornerVal S x * he.tensorCornerVal S y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp [add_mul, hx, hx']
  | tmul s a =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp [mul_add, hy, hy']
    | tmul t b => simp [Algebra.TensorProduct.tmul_mul_tmul, tensorCornerVal_tmul]

private def tensorCornerAlgHom : S ⊗[R] he.Corner →ₐ[S]
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner :=
  AlgHom.ofLinearMap (he.tensorCornerLinearMap S)
    (by
      apply Subtype.ext
      rw [tensorCornerLinearMap_val, Algebra.TensorProduct.one_def, tensorCornerVal_tmul]
      rfl)
    (fun x y => Subtype.ext (he.tensorCornerVal_mul S x y))

private theorem val_tensorCornerAlgHom (x : S ⊗[R] he.Corner) :
    (he.tensorCornerAlgHom S x).val = he.tensorCornerVal S x := (rfl)

private def tensorCornerInverse :
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner →ₗ[S]
      S ⊗[R] he.Corner :=
  (he.compressLinearMap (R := R).baseChange S).comp
    ((he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).cornerValLinearMap (R := S))

private theorem tensorCornerInverse_left (x : S ⊗[R] he.Corner) :
    he.tensorCornerInverse S (he.tensorCornerAlgHom S x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s a =>
    simp only [tensorCornerInverse, LinearMap.comp_apply, cornerValLinearMap_apply,
      val_tensorCornerAlgHom, tensorCornerVal_tmul, LinearMap.baseChange_tmul,
      compressLinearMap_apply, compress_val]

private theorem tensorCornerVal_compress (x : S ⊗[R] A) :
    he.tensorCornerVal S (he.compressLinearMap (R := R).baseChange S x) =
      (1 ⊗ₜ[R] e) * x * (1 ⊗ₜ[R] e) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy, mul_add, add_mul]
  | tmul s a => simp [LinearMap.baseChange_tmul, tensorCornerVal_tmul,
      compressLinearMap_apply, val_compress, Algebra.TensorProduct.tmul_mul_tmul]

private theorem tensorCornerInverse_right
    (x : (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner) :
    he.tensorCornerAlgHom S (he.tensorCornerInverse S x) = x := by
  apply Subtype.ext
  rw [val_tensorCornerAlgHom]
  simp only [tensorCornerInverse, LinearMap.comp_apply, cornerValLinearMap_apply,
    tensorCornerVal_compress]
  rw [← Algebra.TensorProduct.includeRight_apply,
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).mul_corner_val,
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).corner_val_mul]

/-- Scalar extension commutes with idempotent corners, without centrality or flatness
hypotheses. The forward map is induced by the inclusion of the corner in the ambient algebra. -/
def baseChangeCornerAlgEquiv : S ⊗[R] he.Corner ≃ₐ[S]
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner :=
  AlgEquiv.ofBijective (he.tensorCornerAlgHom S)
    ⟨Function.LeftInverse.injective (he.tensorCornerInverse_left S),
      Function.RightInverse.surjective (he.tensorCornerInverse_right S)⟩

/-- On pure tensors the corner comparison is the inclusion on the right factor. -/
@[simp]
theorem val_baseChangeCornerAlgEquiv_tmul (s : S) (a : he.Corner) :
    (he.baseChangeCornerAlgEquiv S (s ⊗ₜ[R] a)).val = s ⊗ₜ[R] a.val :=
  he.tensorCornerVal_tmul S s a

/-- The inverse corner comparison sends a compressed pure tensor to the tensor of its
compression. -/
@[simp]
theorem baseChangeCornerAlgEquiv_symm_compress_tmul (s : S) (a : A) :
    (he.baseChangeCornerAlgEquiv S).symm
        ((he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).compress
          (s ⊗ₜ[R] a)) = s ⊗ₜ[R] he.compress a := by
  apply (he.baseChangeCornerAlgEquiv S).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [val_compress, val_baseChangeCornerAlgEquiv_tmul, val_compress]
  simp only [Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end IsIdempotentElem
