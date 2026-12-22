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
ramification index. At an unramified prime in an essentially finite type algebra,
nonvanishing follows from the local description of unramified morphisms.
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

/-- At an unramified height-one prime `w` of a Dedekind domain essentially of finite type over `ℤ`
lying above `(p)`, the valuation of `p` is `exp (-1)`. -/
theorem intValuation_natCast_of_isUnramifiedAt [Algebra.EssFiniteType ℤ R]
    (w : HeightOneSpectrum R) {p : ℕ}
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [Algebra.IsUnramifiedAt ℤ w.asIdeal] :
    w.intValuation (p : R) = WithZero.exp (-1) := by
  let p0 : Ideal ℤ := w.asIdeal.under ℤ
  let Rp := Localization.AtPrime p0
  let Sq := Localization.AtPrime w.asIdeal
  let : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p0 w.asIdeal
  have : Algebra.EssFiniteType Rp Sq := Algebra.EssFiniteType.of_comp ℤ Rp Sq
  have hmax : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ Sq) = IsLocalRing.maximalIdeal Sq := by
    rw [w.asIdeal.over_def (Ideal.span {(p : ℤ)}), IsScalarTower.algebraMap_eq ℤ Rp Sq,
      ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal]
    exact Algebra.FormallyUnramified.map_maximalIdeal
  have hpR : (p : R) ≠ 0 := by
    intro h0
    apply w.ne_bot
    rw [← Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective Sq w.asIdeal.primeCompl_le_nonZeroDivisors),
      Localization.AtPrime.map_eq_maximalIdeal, ← hmax, Ideal.map_span, Set.image_singleton,
      IsScalarTower.algebraMap_apply ℤ R Sq]
    simp [h0]
  rw [w.intValuation_natCast_eq_exp_neg_ramificationIdx hpR,
    w.asIdeal.ramificationIdx_eq_one ℤ, Nat.cast_one]

end IsDedekindDomain.HeightOneSpectrum
