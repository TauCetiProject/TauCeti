/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Algebras in which a quotient ring embeds

Let `I` be an ideal of a commutative ring `R` and let `K` be an algebra over `R ⧸ I` whose structure
map `R ⧸ I → K` is injective. An element of `R` vanishes in `K` exactly when it lies in `I`.

The main example is the fraction field `K` of `R ⧸ p` for a prime ideal `p`, the function field of
the integral closed subscheme `V(p)` of `Spec R`, or any extension of it. For the residue field of
`p` in place of `K` this is `Ideal.algebraMap_residueField_eq_zero` in Mathlib.

## Main results

* `Ideal.algebraMap_eq_zero_iff_of_faithfulSMul_quotient`: the statement above.
-/

public section

namespace Ideal

/-- If `R ⧸ I` embeds in the algebra `K`, for instance if `K` is the fraction field of `R ⧸ I` for a
prime ideal `I`, then an element of `R` vanishes in `K` if and only if it lies in `I`. -/
theorem algebraMap_eq_zero_iff_of_faithfulSMul_quotient {R : Type*} (K : Type*) [CommRing R]
    [Semiring K] [Algebra R K] {I : Ideal R} [Algebra (R ⧸ I) K] [IsScalarTower R (R ⧸ I) K]
    [FaithfulSMul (R ⧸ I) K] {r : R} : algebraMap R K r = 0 ↔ r ∈ I := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ I) K, FaithfulSMul.algebraMap_eq_zero_iff,
    Quotient.algebraMap_eq, Quotient.eq_zero_iff_mem]

end Ideal
