/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteStability

/-!
# Tensor products of finite-type algebras

The tensor product of two commutative algebras of finite type is of finite type over the base ring.
Mathlib's `Algebra.FiniteType.baseChange` gives finite type over the left factor.
-/

public section

open scoped TensorProduct

/-- The tensor product of two finite-type commutative algebras has finite type over the base. -/
instance Algebra.FiniteType.tensorProduct {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FiniteType R A] [Algebra.FiniteType R B] :
    Algebra.FiniteType R (A ⊗[R] B) :=
  .trans (S := A) inferInstance inferInstance
