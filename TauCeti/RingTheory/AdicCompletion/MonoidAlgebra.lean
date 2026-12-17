/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Adic separatedness of monoid algebras

Adic separatedness of the coefficients suffices even for an infinite basis. In particular,
this applies to permutation modules on coset spaces without any finiteness hypothesis.
-/

public section

/-- A monoid algebra over an adically separated coefficient ring is adically separated
as a module over that ring. The indexing type need not carry a multiplication. -/
instance MonoidAlgebra.isHausdorff {A : Type*} [CommRing A] (I : Ideal A) [IsHausdorff I A]
    (X : Type*) : IsHausdorff I (MonoidAlgebra A X) :=
  .of_free I _
