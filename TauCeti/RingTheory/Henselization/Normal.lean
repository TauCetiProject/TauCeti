/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.IndEtale.Normal
public import TauCeti.RingTheory.Henselization.IndEtale
public import TauCeti.RingTheory.Henselization.Local

/-!
# Henselizations of normal domains

For an integrally closed domain `R` and a maximal ideal `I` of `R`, the henselization of the pair
`(R, I)` is an integrally closed domain (Stacks, Lemma 10.156.6 (06DI)). In particular the
henselization of a local ring that is an integrally closed domain is again one. The henselization
along a maximal ideal is a local ring, ind-étale over `R`, and a local ring ind-étale over a normal
domain is a normal domain (`TauCeti.Algebra.IndEtale.isIntegrallyClosed_of_isLocalRing`). Neither
locality of `R` nor any Noetherian hypothesis is needed.

## Main results

* `TauCeti.Henselization.isDomain_algebra`: the henselization of a normal domain along a maximal
  ideal is a domain.
* `TauCeti.Henselization.isIntegrallyClosed_algebra`: it is integrally closed.

## References

* [Stacks Project, Lemma 10.156.6 (06DI)](https://stacks.math.columbia.edu/tag/06DI)
-/

public section

open IsLocalRing

universe u

namespace TauCeti.Henselization

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (I : Ideal R) [I.IsMaximal]

/-- The localization of `R` at the prime under the maximal ideal of the henselization along `I` is
integrally closed, as a localization of the integrally closed domain `R`. -/
private theorem isIntegrallyClosed_localization_under :
    IsIntegrallyClosed (Localization.AtPrime ((maximalIdeal (algebra I)).under R)) :=
  isIntegrallyClosed_of_isLocalization _ _
    ((maximalIdeal (algebra I)).under R).primeCompl_le_nonZeroDivisors

/-- **The henselization of a normal domain is a domain.** For an integrally closed domain `R` and
a maximal ideal `I`, the henselization of the pair `(R, I)` is a domain. -/
@[stacks 06DI "henselization, domain part"]
instance isDomain_algebra : IsDomain (algebra I) :=
  have := isIntegrallyClosed_localization_under I
  Algebra.IndEtale.isDomain_of_isLocalRing R (algebra I)

/-- **The henselization of a normal domain is integrally closed.** For an integrally closed domain
`R` and a maximal ideal `I`, the henselization of the pair `(R, I)` is an integrally closed
domain. -/
@[stacks 06DI "henselization"]
instance isIntegrallyClosed_algebra : IsIntegrallyClosed (algebra I) :=
  have := isIntegrallyClosed_localization_under I
  Algebra.IndEtale.isIntegrallyClosed_of_isLocalRing R (algebra I)

end TauCeti.Henselization
