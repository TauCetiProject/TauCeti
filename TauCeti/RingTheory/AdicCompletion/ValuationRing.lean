/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Adic completions of pre-valuation rings

This file provides the `PreValuationRing` instance for the `I`-adic completion of an `I`-adically
precomplete `PreValuationRing`, together with surjectivity of `algebraMap R (AdicCompletion I R)`
for an `I`-adically precomplete ring `R`.

## Main results

* `AdicCompletion.algebraMap_surjective`: for an `I`-adically precomplete commutative ring `R`,
  `algebraMap R (AdicCompletion I R)` is surjective.
* `AdicCompletion.preValuationRing_of_isPrecomplete`: instance showing the `I`-adic completion of
  an `I`-adically precomplete `PreValuationRing` is a `PreValuationRing`.

## Provenance

Adapted and generalized from `New.Variety.isCell_principalCompletion` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of
[grh-lean](https://github.com/lsernau/grh-lean)
(commit `b504dd34faadc6232ff7f2655016741b82a431ec`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace AdicCompletion

variable {R : Type*} [CommRing R]

/-- For an `I`-adically precomplete commutative ring `R`, the canonical ring homomorphism
`algebraMap R (AdicCompletion I R)` is surjective. -/
theorem algebraMap_surjective (I : Ideal R) [IsPrecomplete I R] :
    Function.Surjective (algebraMap R (AdicCompletion I R)) := by
  simpa only [Function.Surjective, algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    using of_surjective I R

/-- The `I`-adic completion of an `I`-adically precomplete `PreValuationRing` is a
`PreValuationRing`. -/
instance preValuationRing_of_isPrecomplete [PreValuationRing R] (I : Ideal R)
    [IsPrecomplete I R] : PreValuationRing (AdicCompletion I R) :=
  (algebraMap_surjective I).preValuationRing (algebraMap R (AdicCompletion I R)).toMulHom

end AdicCompletion
