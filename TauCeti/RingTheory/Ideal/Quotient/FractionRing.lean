/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Functions on an integral closed subscheme as elements of its function field

For a prime ideal `p` of a commutative ring `R`, a function on `Spec R` restricts to an element of
the fraction field `K` of `R ⧸ p`, the function field of the integral closed subscheme `V(p)`. The
restriction vanishes exactly when the function lies in `p`. For the residue field of `p` in place of
`K` this is `Ideal.algebraMap_residueField_eq_zero` in Mathlib.

## Main results

* `Ideal.algebraMap_eq_zero_iff_of_isFractionRing_quotient`: the statement above.
-/

public section

namespace Ideal

/-- An element of `R` vanishes in the total ring of fractions `K` of `R ⧸ I`, for instance in the
fraction field of `R ⧸ I` if `I` is prime, if and only if it lies in `I`. -/
theorem algebraMap_eq_zero_iff_of_isFractionRing_quotient {R : Type*} (K : Type*) [CommRing R]
    [CommRing K] [Algebra R K] {I : Ideal R} [Algebra (R ⧸ I) K] [IsScalarTower R (R ⧸ I) K]
    [IsFractionRing (R ⧸ I) K] {r : R} : algebraMap R K r = 0 ↔ r ∈ I := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ I) K,
    (IsFractionRing.injective (R ⧸ I) K).eq_iff' (map_zero _), Quotient.algebraMap_eq,
    Quotient.eq_zero_iff_mem]

end Ideal
