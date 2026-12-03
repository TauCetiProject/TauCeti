/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Etale.IndEtale
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.Etale.IndEtale.Normal
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.QuasiFinite.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.Criterion

/-!
# Valuation rings along étale and ind-étale maps

Let `R` be a valuation ring. For an étale `R`-algebra `S` and a prime `q` of `S`, the local ring
`S_q` is again a valuation ring, and so is every local ring that is ind-étale over `R`. In
particular the henselization of a valuation ring is a valuation ring
(`TauCeti.Henselization.valuationRing`), which is the ring of integers of the henselization of a
valued field.

Both statements come from one criterion (`ValuationRing.of_isAlgebraic`): an integrally closed
local domain into which `R` maps injectively, and which is algebraic over `R`, is a valuation ring.
The local rings in question are integrally closed domains because a valuation ring is integrally
closed and normality ascends along étale and ind-étale maps
(`TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed`,
`TauCeti.Algebra.IndEtale.isIntegrallyClosed_of_isLocalRing`). They are algebraic over `R`
because étale algebras are quasi-finite (`Algebra.QuasiFinite.isAlgebraic`), and `R` maps into them
injectively because they are flat over the domain `R` and nonzero.

The value group of `S_q` is not compared with that of `R` here.

## Main results

* `TauCeti.Algebra.Etale.valuationRing_localization_atPrime`: the local rings of an étale algebra
  over a valuation ring are valuation rings.
* `TauCeti.Algebra.IndEtale.valuationRing_of_isLocalRing`: a local ring ind-étale over a valuation
  ring is a valuation ring.

## References

* [Stacks Project, Lemma 15.125.5](https://stacks.math.columbia.edu/tag/0ASJ), the local rings of
  an étale algebra over a valuation ring.
* [Stacks Project, Lemma 15.125.6](https://stacks.math.columbia.edu/tag/0ASK), the henselization
  of a valuation ring.
-/

public section

open IsLocalRing

namespace TauCeti.Algebra

namespace Etale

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
  have : _root_.Algebra.IsAlgebraic R (Localization.AtPrime q) :=
    _root_.Algebra.QuasiFinite.isAlgebraic R _
  ValuationRing.of_isAlgebraic R

end Etale

namespace IndEtale

universe u

variable (R S : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [CommRing S] [IsLocalRing S]
  [IsDomain S] [Algebra R S] [IndEtale R S]

include R in
/-- **Local rings ind-étale over a valuation ring are valuation rings.** Let `R` be a valuation
ring and `S` a local ring that is ind-étale over `R`. Then `S` is a valuation ring. It is a domain
by `TauCeti.Algebra.IndEtale.isDomain_of_isLocalRing`. -/
@[stacks 0ASK "valuation ring part, for local rings ind-étale over a valuation ring"]
theorem valuationRing_of_isLocalRing : ValuationRing S :=
  have : IsIntegrallyClosed (Localization.AtPrime ((maximalIdeal S).under R)) :=
    isIntegrallyClosed_of_isLocalization _ _
      ((maximalIdeal S).under R).primeCompl_le_nonZeroDivisors
  have := isIntegrallyClosed_of_isLocalRing R S
  have := isAlgebraic R S
  ValuationRing.of_isAlgebraic R

end IndEtale

end TauCeti.Algebra
