/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
public import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
public import TauCeti.RingTheory.Valuation.Discrete.Order

import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# Complements on the `v`-adic valuation of a unit

Mathlib's `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero` is the `v`-adic valuation
restricted to `Kˣ`, valued in `Multiplicative ℤ` rather than `ℤₘ₀`, and Mathlib relates it to
`valuation` through `valuationOfNeZero_eq` and `valuationOfNeZero_eq_iff`; one level up, on the
quotient `Kˣ ⧸ (Kˣ)ⁿ` where the Selmer group `K⟮S, n⟯` lives, Mathlib's
`valuationOfNeZeroMod_mk_eq_one_iff` turns membership in `IsDedekindDomain.selmerGroup` into an
arithmetic condition on a representative. This file adds divisibility and finiteness complements
to that criterion, and transports the valuation mod `n` along ring isomorphisms.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_ringEquivOfRingEquiv`,
  `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_equivOfRingEquiv`: the valuation mod `n`
  transports along a ring isomorphism of Dedekind domains.
* `IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero`: if the `v`-adic valuation of
  a unit is the `n`-th power of that of another unit, then `n` divides its `v`-adic order.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOfPred_valuation_ne_one`: a nonzero element has
  trivial valuation at all but finitely many primes.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOf_ord_valuation_ne_zero`: every element has order
  zero at all but finitely many primes.

Michael Stoll's elliptic-curves formalisation
(`github.com/MichaelStollBayreuth/EllipticCurves`, at commit `66889eada51a`, Apache 2.0, by
Michael Stoll) reaches for a
`HeightOneSpectrum.valuationOfNeZero_eq_iff` in this role; Mathlib now provides it, and its
`m = 1` case `valuationOfNeZero_eq_one_iff` is supplied in
`TauCeti/RingTheory/DedekindDomain/ValuationOfNeZero.lean`, which this file imports — it is
generic, and the completion API needs it without needing the Selmer groups below.
`dvd_toAdd_valuationOfNeZero` and `finite_setOfPred_valuation_ne_one` are adapted from that
source's
`EllipticCurves/Mathlib/Basic.lean`. Following this repository's convention for adapted material,
the upstream authorship is credited here rather than in the copyright header.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- If the valuation of a unit `u` is the `n`-th power of the valuation of a unit `z`, then the
`v`-adic order of `u` is divisible by `n`. -/
theorem dvd_toAdd_valuationOfNeZero (v : HeightOneSpectrum R) {n : ℕ} {u z : Kˣ}
    (h : v.valuation K (u : K) = v.valuation K (z : K) ^ n) :
    (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  have hu : v.valuationOfNeZero u = v.valuationOfNeZero z ^ n := by
    rw [valuationOfNeZero_eq_iff]
    push_cast
    rw [valuationOfNeZero_eq, h]
  exact ⟨Multiplicative.toAdd (v.valuationOfNeZero z), by rw [hu]; simp [toAdd_pow]⟩

/-- A nonzero element of the fraction field of a Dedekind domain has trivial valuation at all
but finitely many primes. -/
theorem finite_setOfPred_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h

/-- An element of the fraction field of a Dedekind domain has nonzero order at only finitely many
primes. -/
theorem finite_setOf_ord_valuation_ne_zero (x : K) :
    {v : HeightOneSpectrum R | (v.valuation K).ord x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (finite_setOfPred_valuation_ne_one hx).subset fun v hv h ↦ hv <| by
      rw [Valuation.ord_def, h, WithZero.log_one, neg_zero]

section RingEquivTransport

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

/-- **The modulo-`n` adic valuation transports along a ring isomorphism.** Pushing a power class
in `Kˣ ⧸ (powMonoidHom n).range` along `IsFractionRing.ringEquivOfRingEquiv e` commutes with
taking the modulo-`n` valuation at `w` when `w` is the image of `v` under `e`. -/
theorem valuationOfNeZeroMod_ringEquivOfRingEquiv (e : R ≃+* R') {v : HeightOneSpectrum R}
    {w : HeightOneSpectrum R'} (hvw : w.asIdeal = Ideal.map e v.asIdeal) (n : ℕ)
    (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :
    w.valuationOfNeZeroMod n
        (QuotientGroup.congrRangePowMonoidHom
          (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv) n x) =
      v.valuationOfNeZeroMod n x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [QuotientGroup.congrRangePowMonoidHom_mk, valuationOfNeZeroMod_mk, valuationOfNeZeroMod_mk,
      valuationOfNeZero_ringEquivOfRingEquiv e hvw]

/-- **The modulo-`n` adic valuation transports to the transported prime `equivOfRingEquiv e v`.** -/
theorem valuationOfNeZeroMod_equivOfRingEquiv (e : R ≃+* R') (v : HeightOneSpectrum R) (n : ℕ)
    (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :
    (equivOfRingEquiv e v).valuationOfNeZeroMod n
        (QuotientGroup.congrRangePowMonoidHom
          (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv) n x) =
      v.valuationOfNeZeroMod n x :=
  valuationOfNeZeroMod_ringEquivOfRingEquiv e (asIdeal_equivOfRingEquiv e v) n x

end RingEquivTransport

end IsDedekindDomain.HeightOneSpectrum

end
