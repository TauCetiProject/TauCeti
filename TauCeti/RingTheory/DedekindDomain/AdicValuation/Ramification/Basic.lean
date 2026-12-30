/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Valuations of rational primes in Dedekind domains

The valuation of a nonzero rational prime at a prime above it is determined by the
ramification index.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- At a height-one prime above `(p)`, the valuation of `p` is `exp (-e)`, where `e` is the
ramification index over `ℤ`, provided `p` is nonzero in `R`. -/
theorem intValuation_natCast_eq_exp_neg_ramificationIdx (w : HeightOneSpectrum R) {p : ℕ}
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hpR : (p : R) ≠ 0) :
    w.intValuation (p : R) = WithZero.exp (-(w.asIdeal.ramificationIdx ℤ : ℤ)) := by
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ R) = Ideal.span {(p : R)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [w.intValuation_eq_exp_neg_multiplicity hpR,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) _
      (by rwa [hmap, Ne, Ideal.span_singleton_eq_bot]), hmap]

end IsDedekindDomain.HeightOneSpectrum
