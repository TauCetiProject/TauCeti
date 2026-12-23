/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Basic

/-!
# Valuations of rational primes in adic completions

The valuation of a rational prime in the completion of a fraction field is determined by
the ramification index when the prime is nonzero in the Dedekind domain.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- In the completion above `(p)`, the valuation of `p` is `exp (-e)` for the ramification index
`e` over the rational integers, provided `p` is nonzero in `R`. -/
theorem valued_natCast_eq_exp_neg_ramificationIdx {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (w : HeightOneSpectrum R) {p : ℕ}
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp : (p : R) ≠ 0) :
    Valued.v (p : w.adicCompletion K) = WithZero.exp (-(w.asIdeal.ramificationIdx ℤ : ℤ)) := by
  simpa only [map_natCast] using
    (w.valuedAdicCompletion_eq_valuation (K := K) (p : R)).trans
      ((w.valuation_of_algebraMap (K := K) (p : R)).trans
        (w.intValuation_natCast_eq_exp_neg_ramificationIdx hp))

end IsDedekindDomain.HeightOneSpectrum
