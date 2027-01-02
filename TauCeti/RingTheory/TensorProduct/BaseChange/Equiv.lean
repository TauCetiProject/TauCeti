/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Isomorphism types after base change

When testing a base change against a prescribed algebra, one may replace the original
algebra by any isomorphic representative.
-/

public section

open scoped TensorProduct

/-- Isomorphic algebras have the same isomorphism type after extension of scalars. -/
theorem AlgEquiv.nonempty_baseChange_algEquiv_iff {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B)
    {S C : Type*} [CommSemiring S] [Algebra R S] [Semiring C] [Algebra S C] :
    Nonempty (S ⊗[R] A ≃ₐ[S] C) ↔ Nonempty (S ⊗[R] B ≃ₐ[S] C) :=
  let f := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e
  (f.equivCongr AlgEquiv.refl).nonempty_congr
