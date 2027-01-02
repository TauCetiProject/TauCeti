/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotients of finite type

Let `I ≤ J` be two-sided ideals of an `R`-algebra `A`. Since `A ⧸ J` is a quotient of `A ⧸ I`, it is
of finite type over `R` if `A ⧸ I` is, without any finiteness assumption on `A`. For commutative
rings: a closed subscheme of an affine scheme of finite type is of finite type, also when both are
given as closed subschemes of a larger one.

## Main results

* `Ideal.finiteType_quotient_of_le`: if `A ⧸ I` is of finite type and `I ≤ J`, so is `A ⧸ J`.
-/

public section

namespace Ideal

/-- If `A ⧸ I` is an algebra of finite type over `R`, so is `A ⧸ J` for every two-sided ideal `J`
containing `I`. -/
theorem finiteType_quotient_of_le {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {I J : Ideal A} [I.IsTwoSided] [J.IsTwoSided] [Algebra.FiniteType R (A ⧸ I)] (hIJ : I ≤ J) :
    Algebra.FiniteType R (A ⧸ J) :=
  .of_surjective (Quotient.factorₐ R hIJ) (Quotient.factor_surjective hIJ)

end Ideal
