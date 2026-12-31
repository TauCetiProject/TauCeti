/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor products of idempotent corners

For idempotents `e` of `A` and `f` of `B`, the tensor product of the corner inclusions
`eAe ⊗ fBf → A ⊗ B` is split by the tensor product of the compressions, so it is injective.
Compressing and then including multiplies by `e ⊗ f` on both sides. Thus the corners of a
tensor product of algebras contain a copy of `eAe ⊗ fBf`, and an element `t` of `A ⊗ B` with
`(e ⊗ f) t (e ⊗ f) = t` comes from it. No flatness is required, since the compressions split the
inclusions as linear maps. So `eAe ⊗ fBf` is the corner of `A ⊗ B` at `e ⊗ f`, as an algebra.

## Main definitions

* `IsIdempotentElem.cornerTensorEquiv`: the isomorphism of algebras
  `eAe ⊗ fBf ≃ (e ⊗ f) (A ⊗ B) (e ⊗ f)`.
-/

public section

open scoped TensorProduct

namespace IsIdempotentElem

variable {R A B : Type*} [CommSemiring R]

section NonUnital

variable [NonUnitalSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalSemiring B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
  {e : A} {f : B} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)

/-- The tensor product of the compressions onto two corners is a retraction of the tensor
product of their inclusions. -/
@[simp]
theorem map_compressLinearMap_map_cornerValLinearMap (s : he.Corner ⊗[R] hf.Corner) :
    TensorProduct.map he.compressLinearMap hf.compressLinearMap
      (TensorProduct.map he.cornerValLinearMap hf.cornerValLinearMap s) = s := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, compressLinearMap_comp_cornerValLinearMap,
    compressLinearMap_comp_cornerValLinearMap, TensorProduct.map_id, LinearMap.id_apply]

/-- The tensor product of the inclusions of two corners is injective. -/
theorem map_cornerValLinearMap_injective :
    Function.Injective (TensorProduct.map (R := R) he.cornerValLinearMap hf.cornerValLinearMap) :=
  Function.LeftInverse.injective (map_compressLinearMap_map_cornerValLinearMap he hf)

/-- Compressing an element `t` of `A ⊗ B` onto the corners of `e` and `f` and including it again
gives `(e ⊗ f) t (e ⊗ f)`. -/
theorem map_cornerValLinearMap_map_compressLinearMap (t : A ⊗[R] B) :
    TensorProduct.map he.cornerValLinearMap hf.cornerValLinearMap
      (TensorProduct.map he.compressLinearMap hf.compressLinearMap t) =
        (e ⊗ₜ[R] f) * t * (e ⊗ₜ[R] f) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp [val_compress, Algebra.TensorProduct.tmul_mul_tmul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, mul_add, add_mul]

/-- The inclusions and the compressions identify `eAe ⊗ fBf` with the corner at `e ⊗ f`. -/
private noncomputable def cornerTensorLinearEquiv :
    he.Corner ⊗[R] hf.Corner ≃ₗ[R] (he.tmul (k := R) hf).Corner :=
  .ofLinearMap
    ((he.tmul (k := R) hf).compressLinearMap ∘ₗ
      TensorProduct.map he.cornerValLinearMap hf.cornerValLinearMap)
    (TensorProduct.map he.compressLinearMap hf.compressLinearMap ∘ₗ
      (he.tmul (k := R) hf).cornerValLinearMap)
    (LinearMap.ext fun x ↦ by simp [map_cornerValLinearMap_map_compressLinearMap])
    (TensorProduct.ext' fun x y ↦ by simp)

private theorem val_cornerTensorLinearEquiv_apply (x : he.Corner ⊗[R] hf.Corner) :
    (he.cornerTensorLinearEquiv hf x).val =
      TensorProduct.map he.cornerValLinearMap hf.cornerValLinearMap x := by
  simp only [cornerTensorLinearEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply,
    compressLinearMap_apply, val_compress]
  rw [← map_cornerValLinearMap_map_compressLinearMap, map_compressLinearMap_map_cornerValLinearMap]

/-- **The corner of a tensor product at a pure tensor of idempotents is the tensor product of the
corners**: `eAe ⊗ fBf ≃ (e ⊗ f) (A ⊗ B) (e ⊗ f)`, induced by the inclusions of the corners. -/
noncomputable def cornerTensorEquiv :
    he.Corner ⊗[R] hf.Corner ≃ₐ[R] (he.tmul (k := R) hf).Corner :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (he.cornerTensorLinearEquiv hf)
    (fun _ _ _ _ ↦ Subtype.ext <| by
      simp [val_cornerTensorLinearEquiv_apply, Algebra.TensorProduct.tmul_mul_tmul])
    (Subtype.ext <| by simp [val_cornerTensorLinearEquiv_apply])

/-- The isomorphism `eAe ⊗ fBf ≃ (e ⊗ f) (A ⊗ B) (e ⊗ f)` is the tensor product of the inclusions
of the corners. -/
theorem val_cornerTensorEquiv_apply (x : he.Corner ⊗[R] hf.Corner) :
    (he.cornerTensorEquiv hf x).val =
      TensorProduct.map he.cornerValLinearMap hf.cornerValLinearMap x :=
  he.val_cornerTensorLinearEquiv_apply hf x

@[simp]
theorem val_cornerTensorEquiv_tmul (x : he.Corner) (y : hf.Corner) :
    (he.cornerTensorEquiv (R := R) hf (x ⊗ₜ y)).val = x.val ⊗ₜ y.val := by
  simp [val_cornerTensorEquiv_apply]

/-- The inverse of `eAe ⊗ fBf ≃ (e ⊗ f) (A ⊗ B) (e ⊗ f)` is the tensor product of the compressions
onto the corners. -/
@[simp]
theorem cornerTensorEquiv_symm_apply (x : (he.tmul (k := R) hf).Corner) :
    (he.cornerTensorEquiv hf).symm x =
      TensorProduct.map he.compressLinearMap hf.compressLinearMap x.val :=
  (AlgEquiv.symm_apply_eq _).2 <| Subtype.ext <| by
    rw [val_cornerTensorEquiv_apply, map_cornerValLinearMap_map_compressLinearMap, mul_corner_val,
      corner_val_mul]

end NonUnital

end IsIdempotentElem
