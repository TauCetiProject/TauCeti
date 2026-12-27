/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Completion of a tensor product along an ideal of the base ring
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {A : Type*} [CommRing A]

/-- The completion of the tensor product with respect to the extension of `J`. -/
abbrev adicCompletion (J : Ideal A) (B C : Type*) [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] :=
  AdicCompletion (J.map (algebraMap A (B ⊗[A] C))) (B ⊗[A] C)

end Algebra.TensorProduct
