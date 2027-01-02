/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor products of algebras without a unit

Mathlib defines the product on `A ⊗[R] B` when `A` and `B` are neither unital nor associative, but
states that exchanging the factors is multiplicative only for unital associative algebras
(`Algebra.TensorProduct.comm`). This file proves it for the linear equivalence `TensorProduct.comm`
without these assumptions.

## Main results

* `TensorProduct.comm_mul`: exchanging the factors is multiplicative.
-/

public section

open scoped TensorProduct

namespace TensorProduct

/-- Exchanging the factors of a tensor product of algebras, which need be neither unital nor
associative, is multiplicative. For unital associative algebras this is `map_mul` for
`Algebra.TensorProduct.comm`. It generalizes a lemma formerly private to
`TauCeti.Algebra.Star.TensorProductLift`, for associative algebras. -/
@[simp]
theorem comm_mul {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [NonUnitalNonAssocSemiring B] [Module R B]
    [SMulCommClass R B B] [IsScalarTower R B B] (x y : A ⊗[R] B) :
    TensorProduct.comm R A B (x * y) = TensorProduct.comm R A B x * TensorProduct.comm R A B y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul a' b' => simp

end TensorProduct
