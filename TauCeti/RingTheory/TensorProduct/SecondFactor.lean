/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Multiplication and commutation on the second factor of a tensor product of algebras

For algebra maps `f : A → C` and `g : B → D`, the map `f ⊗ g : A ⊗ B → C ⊗ D` sends multiplication
of the second factor by `b` to multiplication by `1 ⊗ g b`. If `d` commutes with the range of `g`,
then `1 ⊗ d` commutes with the range of `f ⊗ g`.

## Main results

* `Algebra.TensorProduct.map_lTensor_mulLeft`, `Algebra.TensorProduct.map_lTensor_mulRight`:
  multiplication of the second factor.
* `Algebra.TensorProduct.commute_one_tmul_map`: commutation with the range of `f ⊗ g`.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R A B C D : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C] [Semiring D] [Algebra R D]

/-- The map `f ⊗ g` sends left multiplication of the second factor by `b` to left multiplication
by `1 ⊗ g b`. -/
theorem map_lTensor_mulLeft (f : A →ₐ[R] C) (g : B →ₐ[R] D) (b : B) (t : A ⊗[R] B) :
    map f g ((LinearMap.mulLeft R b).lTensor A t) = (1 ⊗ₜ[R] g b) * map f g t := by
  rw [LinearMap.lTensor_def, ← LinearMap.mulLeft_one, ← LinearMap.mulLeft_tmul,
    LinearMap.mulLeft_apply, map_mul, map_tmul, map_one]

/-- The map `f ⊗ g` sends right multiplication of the second factor by `b` to right multiplication
by `1 ⊗ g b`. -/
theorem map_lTensor_mulRight (f : A →ₐ[R] C) (g : B →ₐ[R] D) (b : B) (t : A ⊗[R] B) :
    map f g ((LinearMap.mulRight R b).lTensor A t) = map f g t * (1 ⊗ₜ[R] g b) := by
  rw [LinearMap.lTensor_def, ← LinearMap.mulRight_one, ← LinearMap.mulRight_tmul,
    LinearMap.mulRight_apply, map_mul, map_tmul, map_one]

/-- If `d` commutes with the range of `g`, then `1 ⊗ d` commutes with the range of `f ⊗ g`. -/
theorem commute_one_tmul_map (f : A →ₐ[R] C) {g : B →ₐ[R] D} {d : D} (hd : ∀ b, Commute d (g b))
    (t : A ⊗[R] B) : Commute (1 ⊗ₜ[R] d) (map f g t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact (Commute.one_left (f a)).tmul (hd b)
  | add s t hs ht => rw [map_add]; exact hs.add_right ht

end Algebra.TensorProduct
