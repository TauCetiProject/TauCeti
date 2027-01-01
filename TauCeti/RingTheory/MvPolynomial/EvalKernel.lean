/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The kernel of an evaluation of polynomials

The kernel of the evaluation `R[X] → A` at a family of elements of a domain `A` is a prime ideal.
This instance makes the localization and the residue field at that kernel available.

## Main results

* `MvPolynomial.isPrime_ker_aeval`: the kernel of an evaluation with values in a domain is prime.
-/

public section

namespace MvPolynomial

/-- The kernel of an evaluation of polynomials with values in a domain is a prime ideal. -/
instance isPrime_ker_aeval {R A σ : Type*} [CommSemiring R] [CommSemiring A] [Nontrivial A]
    [NoZeroDivisors A] [Algebra R A] (x : σ → A) :
    (RingHom.ker (aeval (R := R) x : MvPolynomial σ R →+* A)).IsPrime :=
  RingHom.ker_isPrime _

end MvPolynomial
