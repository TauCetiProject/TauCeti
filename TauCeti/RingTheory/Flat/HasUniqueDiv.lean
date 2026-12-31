/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.RingTheory.Flat.TorsionFree

/-!
# Unique division in symmetric algebras and tensor products

Over a commutative semiring with unique division (`HasUniqueDiv`, a torsion-free additive monoid),
every flat module has unique division (`Module.Flat.hasUniqueDiv`). This file records the
instances this gives for two constructions whose scalars determine the base semiring: the
symmetric algebra of a free module, and the tensor product of two flat modules. Polynomial Fock
spaces and their tensor products, the carriers of free field vertex algebras, are of this form.

## Main results

* `SymmetricAlgebra.instHasUniqueDivOfFree`: the symmetric algebra of a free module has unique
  division.
* `TensorProduct.instHasUniqueDivOfFlat`: a tensor product of flat modules has unique division.
-/

public section

/-- The symmetric algebra of a free module over a commutative semiring with unique division has
unique division. -/
instance SymmetricAlgebra.instHasUniqueDivOfFree {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [HasUniqueDiv R] [Module.Free R M] : HasUniqueDiv (SymmetricAlgebra R M) :=
  Module.Flat.hasUniqueDiv R _

/-- The tensor product of two flat modules over a commutative semiring with unique division has
unique division. -/
instance TensorProduct.instHasUniqueDivOfFlat {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [HasUniqueDiv R] [Module.Flat R M]
    [Module.Flat R N] : HasUniqueDiv (TensorProduct R M N) :=
  Module.Flat.hasUniqueDiv R _
