/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Polynomial.DivX

/-!
# Horner tails in polynomial quotients

Multiplying a Horner tail by the distinguished root recovers the preceding
tail minus its constant coefficient. The first step uses the defining relation
in the quotient. This recurrence computes the trace-dual power basis for
coefficient-extraction Frobenius algebras.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]}

/-- Multiplication by the root recovers the preceding Horner tail, up to its
constant coefficient. The relation need not be monic. -/
theorem mk_iterate_divX_mul_root (i : ℕ) :
    mk g (divX^[i + 1] g) * root g =
      mk g (divX^[i] g) - algebraMap R (AdjoinRoot g) (g.coeff i) := by
  apply eq_sub_of_add_eq
  simpa only [map_add, map_mul, mk_X, mk_C, algebraMap_eq] using
    congrArg (mk g) (iterate_divX_succ_mul_X_add_C i g)

end AdjoinRoot
