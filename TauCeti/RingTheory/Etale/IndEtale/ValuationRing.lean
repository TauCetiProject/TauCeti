/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Etale.IndEtale
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.Etale.IndEtale.Normal
import TauCeti.RingTheory.Valuation.ValuationRing.Criterion

/-!
# Valuation rings along ind-étale maps

Let `R` be a valuation ring. Every local ring that is ind-étale over `R` is again a valuation ring.
In particular the henselization of a valuation ring is a valuation ring
(`TauCeti.Henselization.valuationRing_algebra`), which is the ring of integers of the
henselization of a valued field. The étale counterpart is
`TauCeti.Algebra.Etale.valuationRing_localization_atPrime`.

The statement comes from a criterion (`ValuationRing.of_isAlgebraic`): an integrally closed local
domain into which `R` maps injectively, and which is algebraic over `R`, is a valuation ring. A
local ring ind-étale over `R` is an integrally closed domain because a valuation ring is integrally
closed and normality ascends along ind-étale maps
(`TauCeti.Algebra.IndEtale.isIntegrallyClosed_of_isLocalRing`). It is algebraic over `R` because
étale algebras are quasi-finite (`TauCeti.Algebra.IndEtale.isAlgebraic`), and `R` maps into it
injectively because it is flat over the domain `R` and nonzero.

The value group is not compared with that of `R` here.

## Main results

* `TauCeti.Algebra.IndEtale.valuationRing_of_isLocalRing`: a local ring ind-étale over a valuation
  ring is a valuation ring.

## References

* [Stacks Project, Lemma 15.125.6](https://stacks.math.columbia.edu/tag/0ASK), the henselization
  of a valuation ring.
-/

public section

universe u

namespace TauCeti.Algebra.IndEtale

variable (R S : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [CommRing S] [IsLocalRing S]
  [IsDomain S] [Algebra R S] [IndEtale R S]

include R in
/-- **Local rings ind-étale over a valuation ring are valuation rings.** Let `R` be a valuation
ring and `S` a local ring that is ind-étale over `R`. Then `S` is a valuation ring. It is a domain
by `TauCeti.Algebra.IndEtale.isDomain_of_isLocalRing`. -/
@[stacks 0ASK "valuation ring part, for local rings ind-étale over a valuation ring"]
theorem valuationRing_of_isLocalRing : ValuationRing S :=
  have := isIntegrallyClosed_localization_under R S
  have := isIntegrallyClosed_of_isLocalRing R S
  ValuationRing.of_isAlgebraic R

end TauCeti.Algebra.IndEtale
