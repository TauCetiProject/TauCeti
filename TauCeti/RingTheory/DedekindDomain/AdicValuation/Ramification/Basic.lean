/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.RamificationInertia.Ramification

import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.Unramified.LocalRing

/-!
# Valuations of rational primes in Dedekind domains

The valuation of a nonzero rational prime at a prime above it is determined by the
ramification index. At an unramified prime, the closed fiber of the local map is a field
because the base residue field is perfect. Thus the rational prime generates the maximal
ideal in the localization, without a finite-type hypothesis.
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

/-- At an unramified height-one prime `w` of a Dedekind domain lying above `(p)`, the valuation
of `p` is `exp (-1)`. -/
theorem intValuation_natCast_of_isUnramifiedAt
    (w : HeightOneSpectrum R) {p : ℕ}
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [Algebra.IsUnramifiedAt ℤ w.asIdeal] :
    w.intValuation (p : R) = WithZero.exp (-1) := by
  let Sq := Localization.AtPrime w.asIdeal
  have hmax : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ Sq) = IsLocalRing.maximalIdeal Sq := by
    rw [w.asIdeal.over_def (Ideal.span {(p : ℤ)})]
    exact Ideal.map_eq_maximalIdeal_of_isUnramifiedAt _ _
  have hpR : (p : R) ≠ 0 := by
    intro h0
    apply w.ne_bot
    rw [← Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective Sq w.asIdeal.primeCompl_le_nonZeroDivisors),
      Localization.AtPrime.map_eq_maximalIdeal, ← hmax, Ideal.map_span, Set.image_singleton,
      IsScalarTower.algebraMap_apply ℤ R Sq]
    simp [h0]
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R w.ne_bot Sq
  rw [w.intValuation_natCast_eq_exp_neg_ramificationIdx hpR,
    Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow (Ideal.span {(p : ℤ)})
      w.asIdeal 1 (by rwa [pow_one]), Nat.cast_one]

end IsDedekindDomain.HeightOneSpectrum
