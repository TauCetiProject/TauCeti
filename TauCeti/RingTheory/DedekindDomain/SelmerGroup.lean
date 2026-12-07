/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
public import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero

import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# Complements on the `v`-adic valuation of a unit

Mathlib's `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero` is the `v`-adic valuation
restricted to `Kˣ`, valued in `Multiplicative ℤ` rather than `ℤₘ₀`, and Mathlib relates it to
`valuation` only through the coercion `valuationOfNeZero_eq`. This file adds the triviality
criterion in the uncoerced form, and the corresponding criterion one level up, on the quotient
`Kˣ ⧸ (Kˣ)ⁿ` where the Selmer group `K⟮S, n⟯` lives: there triviality of `valuationOfNeZeroMod`
is divisibility by `n` of the valuation. That second criterion is what turns membership in
`IsDedekindDomain.selmerGroup` from a statement about a quotient into an arithmetic condition on
a representative.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk`: the valuation mod `n` of the class
  of a unit is its valuation reduced mod `n`.
* `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff`: the class of a unit
  has trivial `v`-adic `valuationOfNeZeroMod n` exactly when `n` divides its `v`-adic valuation.
* `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_ringEquivOfRingEquiv`,
  `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_equivOfRingEquiv`: the valuation mod `n`
  transports along a ring isomorphism of Dedekind domains.
* `IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero`: if the `v`-adic valuation of
  a unit is the `n`-th power of that of another unit, then `n` divides its `v`-adic order.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOfPred_valuation_ne_one`: a nonzero element has
  trivial valuation at all but finitely many primes.

Michael Stoll's elliptic-curves formalisation
(`github.com/MichaelStollBayreuth/EllipticCurves`, at commit `66889eada51a`, Apache 2.0, by
Michael Stoll) reaches for a
`HeightOneSpectrum.valuationOfNeZero_eq_iff` in this role; no such lemma exists at our Mathlib
pin, so it and its `m = 1` case `valuationOfNeZero_eq_one_iff` are supplied in
`TauCeti/RingTheory/DedekindDomain/ValuationOfNeZero.lean`, which this file imports — they are
generic, and the completion API needs them without needing the Selmer groups below.
`valuationOfNeZeroMod_mk_eq_one_iff`, `dvd_toAdd_valuationOfNeZero` and
`finite_setOfPred_valuation_ne_one` are adapted from that source's
`EllipticCurves/Mathlib/Basic.lean`. Following this repository's convention for adapted material,
the upstream authorship is credited here rather than in the copyright header.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The `v`-adic valuation mod `n` of the class of a unit `u` in `Kˣ ⧸ (Kˣ)ⁿ` is the `v`-adic
valuation of `u` reduced mod `n`. This is the defining equation of Mathlib's
`valuationOfNeZeroMod`, which passes between `Multiplicative (ℤ ⧸ _)` and `Multiplicative ℤ ⧸ _`
by defeq; stating it once here keeps that unfolding out of every proof that evaluates it. It is
not a `simp` lemma, so that `valuationOfNeZeroMod_mk_eq_one_iff` below stays in `simp` normal
form. -/
theorem valuationOfNeZeroMod_mk (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl

/-- The class of a unit `u` in `Kˣ ⧸ (Kˣ)ⁿ` has trivial `v`-adic valuation mod `n` exactly when
`n` divides the `v`-adic valuation of `u`. Membership in `IsDedekindDomain.selmerGroup` is the
conjunction of these conditions over the primes away from `S`, so this is what expresses that
membership as an arithmetic condition on a representative. -/
@[simp]
theorem valuationOfNeZeroMod_mk_eq_one_iff (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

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
