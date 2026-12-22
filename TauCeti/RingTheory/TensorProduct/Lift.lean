/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Algebra maps out of a tensor product as lifts

An algebra map out of `A ⊗[R] B` is the lift of its restrictions to the two factors
(`Algebra.TensorProduct.lift_comp_includeLeft_comp_includeRight`). For a commutative target,
Mathlib's `Algebra.TensorProduct.productMap` expresses the same lift.

In the tensor cube `S ⊗[R] (S ⊗[R] S)` with its three coordinate maps `x₁`, `x₂`, `x₃` from `S`,
the maps `S ⊗[R] S → S ⊗[R] (S ⊗[R] S)` given by pairs of coordinates are the usual insertions of
a tensor factor `1`. The pair `(x₂, x₃)` gives `includeRight`, by the previous statement. The pairs
`(x₁, x₂)` and `(x₁, x₃)` give the tensor products of the identity with `includeLeft` and with
`includeRight`, by `Algebra.TensorProduct.lift_includeLeft_includeRight_comp`.
-/

public section

open TensorProduct

namespace Algebra.TensorProduct

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]

/-- An algebra map out of a tensor product is the lift of its restrictions to the two factors. -/
@[simp]
theorem lift_comp_includeLeft_comp_includeRight (φ : A ⊗[R] B →ₐ[R] C)
    (h : ∀ a b, Commute (φ.comp includeLeft a) (φ.comp includeRight b)) :
    lift (φ.comp includeLeft) (φ.comp includeRight) h = φ := by
  ext <;> simp

/-- The lift of the first inclusion and of an algebra map followed by the second inclusion is the
base change of the algebra map. -/
@[simp]
theorem lift_includeLeft_includeRight_comp (g : B →ₐ[R] C)
    (h : ∀ (a : A) (b : B), Commute ((includeLeft : A →ₐ[R] A ⊗[R] C) a)
      ((includeRight : C →ₐ[R] A ⊗[R] C).comp g b)) :
    lift includeLeft (includeRight.comp g) h = map (.id R A) g := by
  ext <;> simp

end Algebra.TensorProduct
