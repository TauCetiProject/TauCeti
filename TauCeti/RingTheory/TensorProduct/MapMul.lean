/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

import TauCeti.Algebra.Group.Units.Hom

/-!
# Tensor products of algebra maps and multiplication

Let `g` and `g'` be algebra maps with `g' b = u * g b * v` for all `b`; the typical case is
`v = u⁻¹`, where `g'` is `g` followed by an inner automorphism. Then tensoring with a further
algebra map `f` multiplies by `1 ⊗ u` and `1 ⊗ v`, or by `u ⊗ 1` and `v ⊗ 1` when the maps sit
in the left factor. This computes how the coproduct of a bialgebra acts on one leg of a tensor
after the coproduct has been conjugated. In a longer product, the factors `1 ⊗ u` and `1 ⊗ u⁻¹`
cancel.

The tensor product `f ⊗ g` of two algebra maps is also semilinear over `f`, for the action of the
first factor on the tensor product. If `f a = 0`, it sends `1 + a ⊗ b` to `1`.

## Main results

* `Algebra.TensorProduct.map_apply_smul`: `(f ⊗ g) (a • z) = f a • (f ⊗ g) z`.
* `Algebra.TensorProduct.map_one_add_tmul_of_map_eq_zero`: `(f ⊗ g) (1 + a ⊗ b) = 1` if `f a = 0`.
* `Algebra.TensorProduct.map_apply_of_forall_eq_mul_mul`: both tensor factors at once.
* `Algebra.TensorProduct.map_apply_of_forall_eq_mul_mul_left`,
  `Algebra.TensorProduct.map_apply_of_forall_eq_mul_mul_right`: one tensor factor at a time.
* `Algebra.TensorProduct.one_tmul_mul_inv_cancel_left`: cancellation of `1 ⊗ u` against
  `1 ⊗ u⁻¹`.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R A B C D : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [Semiring C] [Algebra R C] [Semiring D] [Algebra R D]

/-- If `f' a = u * f a * v` for all `a` and `g' b = u' * g b * v'` for all `b`, then `f' ⊗ g'` is
`f ⊗ g` multiplied by `u ⊗ u'` on the left and by `v ⊗ v'` on the right. -/
theorem map_apply_of_forall_eq_mul_mul {f f' : A →ₐ[R] C} {g g' : B →ₐ[R] D} {u v : C} {u' v' : D}
    (hf : ∀ a, f' a = u * f a * v) (hg : ∀ b, g' b = u' * g b * v') (x : A ⊗[R] B) :
    map f' g' x = (u ⊗ₜ u') * map f g x * (v ⊗ₜ v') := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [hf, hg]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

/-- If `f' a = u * f a * v` for all `a`, then `f' ⊗ g` is `f ⊗ g` multiplied by `u ⊗ 1` on the
left and by `v ⊗ 1` on the right. -/
theorem map_apply_of_forall_eq_mul_mul_left {f f' : A →ₐ[R] C} {u v : C}
    (hf : ∀ a, f' a = u * f a * v) (g : B →ₐ[R] D) (x : A ⊗[R] B) :
    map f' g x = (u ⊗ₜ 1) * map f g x * (v ⊗ₜ 1) :=
  map_apply_of_forall_eq_mul_mul hf (by simp) x

/-- If `g' b = u * g b * v` for all `b`, then `f ⊗ g'` is `f ⊗ g` multiplied by `1 ⊗ u` on the
left and by `1 ⊗ v` on the right. -/
theorem map_apply_of_forall_eq_mul_mul_right (f : A →ₐ[R] C) {g g' : B →ₐ[R] D} {u v : D}
    (hg : ∀ b, g' b = u * g b * v) (x : A ⊗[R] B) :
    map f g' x = (1 ⊗ₜ u) * map f g x * (1 ⊗ₜ v) :=
  map_apply_of_forall_eq_mul_mul (by simp) hg x

/-- Multiplication by `1 ⊗ u` on the left cancels multiplication by `1 ⊗ u⁻¹`, for a unit `u` of the
second factor. -/
theorem one_tmul_mul_inv_cancel_left (u : Bˣ) (x : A ⊗[R] B) :
    ((1 : A) ⊗ₜ[R] (u : B)) * ((1 ⊗ₜ (↑u⁻¹ : B)) * x) = x :=
  map_units_mul_inv_cancel_left (includeRight : B →ₐ[R] A ⊗[R] B) u x

/-- The tensor product `f ⊗ g` of two algebra maps carries multiplication by an element `a` of the
first factor to multiplication by `f a`. -/
@[simp]
theorem map_apply_smul {R S A B C D : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Semiring B]
    [Algebra R B] [Semiring C] [Algebra R C] [Algebra S C] [IsScalarTower R S C] [Semiring D]
    [Algebra R D] (f : A →ₐ[S] C) (g : B →ₐ[R] D) (a : A) (z : A ⊗[R] B) :
    map f g (a • z) = f a • map f g z := by
  induction z using TensorProduct.inductionOn with
  | tmul x b => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- If `f a = 0`, the tensor product `f ⊗ g` of two algebra maps sends `1 + a ⊗ b` to `1`. -/
theorem map_one_add_tmul_of_map_eq_zero {R S A B C D : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Semiring B]
    [Algebra R B] [Semiring C] [Algebra R C] [Algebra S C] [IsScalarTower R S C] [Semiring D]
    [Algebra R D] {f : A →ₐ[S] C} {a : A} (ha : f a = 0) (g : B →ₐ[R] D) (b : B) :
    map f g (1 + a ⊗ₜ[R] b) = 1 := by
  rw [map_add, map_one, map_tmul, ha, TensorProduct.zero_tmul, add_zero]

end Algebra.TensorProduct
