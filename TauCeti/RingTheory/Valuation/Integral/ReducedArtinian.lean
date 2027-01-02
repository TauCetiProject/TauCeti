/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
public import TauCeti.RingTheory.Valuation.Integral.Prufer
import TauCeti.RingTheory.Bezout.Pi
import TauCeti.RingTheory.PruferDomain.Overring
import TauCeti.RingTheory.PruferDomain.Semilocal

/-!
# The integral closure of a valuation ring in a finite reduced algebra

Let `O` be a valuation subring of a field `K` and `E` a finite reduced `K`-algebra, that is, a
finite product of finite extensions of `K`; for instance a quadratic étale algebra, which is either
a quadratic field extension or `K × K`. This file shows that the integral closure of `O` in `E` is a
Bézout ring, with no separability and no discreteness assumption. In this generality it need not be
a finite `O`-module. As `E` is its total ring of fractions
(`TauCeti.isFractionRing_integralClosure`), full lattices over it in finite free `E`-modules are
free (`Submodule.IsFullLattice.free_of_isBezout`).

## Main results

* `ValuationSubring.isBezout_integralClosure`: the integral closure of a valuation ring in a finite
  reduced algebra over its fraction field is a Bézout ring.

## References

* [R. Gilmer, *Multiplicative Ideal Theory*], §19 and Theorem 22.1.
-/

public section

namespace ValuationSubring

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The integral closure of a valuation ring in a finite field extension is a Bézout domain: it is
a Prüfer domain with finitely many maximal ideals. -/
private theorem isBezout_integralClosure_field (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] : IsBezout (integralClosure O L) :=
  have : FaithfulSMul O L := .trans O K L
  TauCeti.IsPruferDomain.isBezout_of_finite_maximalSpectrum

/-- **The integral closure of a valuation ring in a finite reduced algebra is a Bézout ring.** Let
`O` be a valuation subring of `K` and `E` a finite reduced `K`-algebra. Every finitely generated
ideal of the integral closure of `O` in `E` is principal. -/
instance isBezout_integralClosure (E : Type*) [CommRing E] [Algebra K E] [Module.Finite K E]
    [IsReduced E] : IsBezout (integralClosure O E) := by
  have : IsArtinianRing E := .of_finite K E
  have (𝔪 : MaximalSpectrum E) : IsBezout (integralClosure O (E ⧸ 𝔪.asIdeal)) :=
    have := 𝔪.isMaximal
    let := Ideal.Quotient.field 𝔪.asIdeal
    O.isBezout_integralClosure_field (E ⧸ 𝔪.asIdeal)
  exact (IsArtinianRing.integralClosureEquivPi O E).symm.surjective.isBezout
    (IsArtinianRing.integralClosureEquivPi O E).symm.toRingHom

end ValuationSubring
