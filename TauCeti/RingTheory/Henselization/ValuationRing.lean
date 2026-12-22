/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RingTheory.Henselization.Normal
import TauCeti.RingTheory.Etale.IndEtale.ValuationRing

/-!
# The henselization of a valuation ring

The henselization of a valuation ring `R`, that is, the henselization of the pair `(R, 𝔪)` for the
maximal ideal `𝔪` of `R`, is again a valuation ring: it is a local ring ind-étale over `R`
(`TauCeti.Algebra.IndEtale.valuationRing_of_isLocalRing`). Together with the local homomorphism
`R → Rʰ`, which is injective since `Rʰ` is flat over `R`, and the isomorphism of residue fields
(`TauCeti.Henselization.residueFieldEquiv`), this makes `R ⊆ Rʰ` an extension of valuation rings
with the same residue field. This valuation ring is the ring of integers of the henselization of a
valued field.

The comparison of the value groups of `R` and `Rʰ` is not made here.

## Main results

* `TauCeti.Henselization.valuationRing_algebra`: the henselization of a valuation ring is a
  valuation ring.

## References

* [Stacks Project, Lemma 15.125.6](https://stacks.math.columbia.edu/tag/0ASK)
-/

public section

open IsLocalRing

universe u

namespace TauCeti.Henselization

variable (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]

/-- **The henselization of a valuation ring is a valuation ring.** -/
@[stacks 0ASK "valuation ring part"]
instance valuationRing_algebra : ValuationRing (algebra (maximalIdeal R)) :=
  Algebra.IndEtale.valuationRing_of_isLocalRing R (algebra (maximalIdeal R))

-- The henselization of a valuation ring contains it: being flat and nonzero over the domain `R`,
-- it is torsion free, so `R` acts faithfully.
example : FaithfulSMul R (algebra (maximalIdeal R)) :=
  inferInstance

-- The henselization of a valuation subring of a field is a valuation ring.
example {K : Type u} [Field K] (V : ValuationSubring K) :
    ValuationRing (algebra (maximalIdeal V)) :=
  inferInstance

end TauCeti.Henselization
