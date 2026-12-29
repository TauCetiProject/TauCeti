/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Tensor products of algebra maps differing by two-sided multiplication

Let `g` and `g'` be algebra maps with `g' b = u * g b * v` for all `b`; the typical case is
`v = u⁻¹`, where `g'` is `g` followed by an inner automorphism. Then tensoring with a further
algebra map `f` multiplies by `1 ⊗ u` and `1 ⊗ v`, or by `u ⊗ 1` and `v ⊗ 1` when the maps sit
in the left factor. This computes how the coproduct of a bialgebra acts on one leg of a tensor
after the coproduct has been conjugated. The factor `u ⊗ 1` is an element of `(B ⊗ C) ⊗ D` when
`u` is itself a tensor; its reassociation is computed here as well.

## Main results

* `Algebra.TensorProduct.map_apply_of_forall_eq_mul_mul_left`,
  `Algebra.TensorProduct.map_apply_of_forall_eq_mul_mul_right`: the two tensor factors.
* `Algebra.TensorProduct.assoc_tmul_one`: reassociating `y ⊗ 1` inserts a unit after the second
  factor of `y`.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R A B C D : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [Semiring C] [Algebra R C] [Semiring D] [Algebra R D]

/-- If `f' a = u * f a * v` for all `a`, then `f' ⊗ g` is `f ⊗ g` multiplied by `u ⊗ 1` on the
left and by `v ⊗ 1` on the right. -/
theorem map_apply_of_forall_eq_mul_mul_left {f f' : A →ₐ[R] C} {u v : C}
    (hf : ∀ a, f' a = u * f a * v) (g : B →ₐ[R] D) (x : A ⊗[R] B) :
    map f' g x = (u ⊗ₜ 1) * map f g x * (v ⊗ₜ 1) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [hf]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

/-- If `g' b = u * g b * v` for all `b`, then `f ⊗ g'` is `f ⊗ g` multiplied by `1 ⊗ u` on the
left and by `1 ⊗ v` on the right. -/
theorem map_apply_of_forall_eq_mul_mul_right (f : A →ₐ[R] C) {g g' : B →ₐ[R] D} {u v : D}
    (hg : ∀ b, g' b = u * g b * v) (x : A ⊗[R] B) :
    map f g' x = (1 ⊗ₜ u) * map f g x * (1 ⊗ₜ v) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [hg]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

section AssocTower

variable {R S T A B C : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [CommSemiring T]
  [Algebra R T] [Algebra S T] [Semiring A] [Algebra R A] [Algebra S A]
  [Algebra T A] [IsScalarTower R S A] [IsScalarTower R T A] [IsScalarTower S T A] [Semiring B]
  [Algebra R B] [Algebra S B] [IsScalarTower R S B] [Semiring C] [Algebra R C]

/-- Reassociating `y ⊗ 1` inserts a unit after the second factor of `y`. This is the form of
`TensorProduct.assoc_symm_map_id_includeLeft` that rewrites from left to right parentheses. -/
theorem assoc_tmul_one (y : A ⊗[S] B) :
    Algebra.TensorProduct.assoc R S T A B C (y ⊗ₜ 1) =
      map (AlgHom.id T A) (includeLeft : B →ₐ[S] B ⊗[R] C) y :=
  ((AlgEquiv.symm_apply_eq _).mp (TensorProduct.assoc_symm_map_id_includeLeft y)).symm

end AssocTower

end Algebra.TensorProduct
