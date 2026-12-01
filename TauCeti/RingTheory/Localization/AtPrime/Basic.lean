/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The algebra structure between localizations at primes lying over each other

For a prime `P` of an `A`-algebra `B` lying over a prime `p` of `A`, Mathlib's
`Localization.AtPrime.algebraOfLiesOver p P` makes `Localization.AtPrime P` an algebra over
`Localization.AtPrime p`. It is not an instance, so statements involving it may meet another
algebra structure between the same localizations.

## Main results

* `Localization.AtPrime.algebraOfLiesOver_eq`: every algebra structure on
  `Localization.AtPrime P` over `Localization.AtPrime p` compatible with that of `A` is
  `Localization.AtPrime.algebraOfLiesOver p P`.
-/

public section

namespace Localization.AtPrime

/-- Every algebra structure on `Localization.AtPrime P` over `Localization.AtPrime p` compatible
with that of `A` is `Localization.AtPrime.algebraOfLiesOver p P`. -/
theorem algebraOfLiesOver_eq {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [alg : Algebra (Localization.AtPrime p) (Localization.AtPrime P)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime P)] :
    algebraOfLiesOver p P = alg :=
  Algebra.algebra_ext _ _ <| RingHom.ext_iff.mp (algebraMap_eq p P).symm

end Localization.AtPrime
