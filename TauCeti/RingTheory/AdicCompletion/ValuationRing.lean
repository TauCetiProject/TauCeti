/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Adic completions of pre-valuation rings

This file provides the `PreValuationRing` instance for the `I`-adic completion of an `I`-adically
precomplete `PreValuationRing`.

## Main results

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

/-- The `I`-adic completion of an `I`-adically precomplete `PreValuationRing` is a
`PreValuationRing`. -/
instance preValuationRing_of_isPrecomplete [PreValuationRing R] (I : Ideal R)
    [IsPrecomplete I R] : PreValuationRing (AdicCompletion I R) :=
  (algebraMap_surjective I).preValuationRing (algebraMap R (AdicCompletion I R)).toMulHom

end AdicCompletion
