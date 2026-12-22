/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor products of idempotent corners

For idempotents `e` of `A` and `f` of `B`, the tensor product of the corner inclusions
`eAe ⊗ fBf → A ⊗ B` is split by the tensor product of the compressions, so it is injective.
Compressing and then including multiplies by `e ⊗ f` on both sides. Thus the corners of a
tensor product of algebras contain a copy of `eAe ⊗ fBf`, and an element `t` of `A ⊗ B` with
`(e ⊗ f) t (e ⊗ f) = t` comes from it. No flatness is required, since the compressions split the
inclusions as linear maps.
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

end NonUnital

variable [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {e : A} {f : B} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)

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

end IsIdempotentElem
