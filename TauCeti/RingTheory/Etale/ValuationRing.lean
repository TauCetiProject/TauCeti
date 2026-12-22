/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.QuasiFinite.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.Criterion

/-!
# Valuation rings along étale maps

Let `R` be a valuation ring. For an étale `R`-algebra `S` and a prime `q` of `S`, the local ring
`S_q` is again a valuation ring. The ind-étale counterpart, which covers the henselization of a
valuation ring, is `TauCeti.Algebra.IndEtale.valuationRing_of_isLocalRing`.

The statement comes from a criterion (`ValuationRing.of_isAlgebraic`): an integrally closed local
domain into which `R` maps injectively, and which is algebraic over `R`, is a valuation ring. The
local ring `S_q` is integrally closed because a valuation ring is integrally closed and normality
ascends along étale maps
(`TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed`). It is
algebraic over `R` because étale algebras are quasi-finite (`Algebra.QuasiFinite.isAlgebraic`), and
`R` maps into it injectively because it is flat over the domain `R` and nonzero.

The value group of `S_q` is not compared with that of `R` here.

## Main results

* `TauCeti.Algebra.Etale.valuationRing_localization_atPrime`: the local rings of an étale algebra
  over a valuation ring are valuation rings.

## References

* [Stacks Project, Lemma 15.125.5](https://stacks.math.columbia.edu/tag/0ASJ), the local rings of
  an étale algebra over a valuation ring.
-/

public section

namespace TauCeti.Algebra.Etale

variable (R : Type*) {S : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [CommRing S]
  [Algebra R S] [_root_.Algebra.Etale R S]

include R in
/-- **The local rings of an étale algebra over a valuation ring are valuation rings.** Let `R` be
a valuation ring and `S` an étale `R`-algebra. For every prime `q` of `S`, the local ring `S_q` is
a valuation ring. It is a domain by
`TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed`. -/
@[stacks 0ASJ "valuation ring part, at every prime"]
theorem valuationRing_localization_atPrime (q : Ideal S) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] : ValuationRing (Localization.AtPrime q) :=
  have := isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed R q
  ValuationRing.of_isAlgebraic R

end TauCeti.Algebra.Etale
