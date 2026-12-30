/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The flip of a tensor product of algebras

Mathlib's `Algebra.TensorProduct.comm` is the isomorphism `A ⊗[R] B ≃ₐ[R] B ⊗[R] A` that exchanges
the two factors.

## Main statements

* `Algebra.TensorProduct.comm_comm`: exchanging the factors twice is the identity. This is the
  algebra form of Mathlib's `TensorProduct.comm_comm`.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- The flip of algebras is an involution. -/
@[simp]
theorem comm_comm (x : A ⊗[R] B) :
    Algebra.TensorProduct.comm R B A (Algebra.TensorProduct.comm R A B x) = x := by
  rw [← Algebra.TensorProduct.comm_symm, AlgEquiv.symm_apply_apply]

end Algebra.TensorProduct
