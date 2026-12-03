/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Cyclotomic divisibility for rational powers of Teichmüller lifts

For `x` in a commutative ring `R`, writing `x ^ m - 1 = (∑ i < m, x ^ i) * (x - 1)` and
`x ^ l - 1 = (∑ i < l, x ^ i) * (x - 1)` shows that `c ∣ ∑ i < l, x ^ i` and
`IsUnit (∑ i < m, x ^ i)` imply `c * (x ^ m - 1) ∣ x ^ l - 1`. When a local ring homomorphism
`π : R →+* Q` satisfies `π x = q ζ` for a primitive `l`-th root of unity `ζ` (`1 < l`) in a domain
`A` and `m` is coprime to `l`, `IsPrimitiveRoot.geom_sum_isUnit` makes `∑ i < m, x ^ i` a unit in
`R`. Applied to a compatible system of rational roots `r : Multiplicative ℚ≥0 →* R` at a
non-integer `a : ℚ≥0` (`1 < a.den`), this gives `c * (r (ofAdd a) - 1) ∣ r (ofAdd 1) - 1`.

In the `p`-adic Hodge theory setting, for a `p`-adically complete domain `A` with
`¬IsUnit (p : A)`, a ring map `ι : W(A♭) →+* R`, and a local homomorphism `π : R →+* Q` satisfying
`π ∘ ι = q ∘ θ` for Fontaine's map `θ : W(A♭) →+* A` with `ker θ ≤ (ξ)`, any divisor `c` of `ι ξ`
gives `c * (ι [ε a] - 1) ∣ ι [ε 1] - 1` whenever `(ε (1 / a.den))♯` is a primitive `a.den`-th root
of unity. Specializing `π` to `R → R ⧸ factorialDvdPowIdeal R` when `(p : R) ∈ Ring.jacobson R`
(in particular when `R` is `p`-adically complete, such as `A_max`) and `c = p` yields
`p * (ι [ε a] - 1) ∣ ι [ε 1] - 1`.

## Main results

* `TauCeti.mul_pow_sub_one_dvd_pow_sub_one`: `c * (x ^ m - 1) ∣ x ^ l - 1` from geometric sums.
* `TauCeti.isUnit_sum_range_pow_of_isLocalHom`: pulling back `IsPrimitiveRoot.geom_sum_isUnit`
  along a local homomorphism.
* `TauCeti.mul_pow_sub_one_dvd_pow_sub_one_of_isLocalHom`,
  `TauCeti.mul_apply_sub_one_dvd_apply_one_sub_one`: coprime and `ℚ≥0`-indexed divisibility.
* `TauCeti.Perfectoid.mul_map_teichmuller_sub_one_dvd`,
  `TauCeti.Perfectoid.natCast_mul_map_teichmuller_sub_one_dvd`,
  `TauCeti.Perfectoid.natCast_mul_map_teichmuller_sub_one_dvd_of_isAdicComplete`: Fontaine `θ`
  and divided-power quotient specializations.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
(`New.Variety.CrysPeriodAlgebra.p_mul_teichmuller_sub_one_dvd`).
-/

public section

namespace TauCeti

section CommRing

variable {A R Q : Type*} [CommRing R]

/-- If `c` divides `∑ i < l, x ^ i` and `∑ i < m, x ^ i` is a unit, then
`c * (x ^ m - 1) ∣ x ^ l - 1`. -/
theorem mul_pow_sub_one_dvd_pow_sub_one {c x : R} {m l : ℕ}
    (hc : c ∣ ∑ i ∈ Finset.range l, x ^ i) (hu : IsUnit (∑ i ∈ Finset.range m, x ^ i)) :
    c * (x ^ m - 1) ∣ x ^ l - 1 := by
  simpa only [geom_sum_mul] using mul_dvd_mul hc (hu.mul_left_dvd.mpr (dvd_refl (x - 1)))

variable [CommRing A] [IsDomain A] [CommRing Q]

/-- If a local ring homomorphism `π : R →+* Q` satisfies `π x = q ζ` for a primitive `l`-th root
of unity `ζ` (`1 < l`) in a domain `A` and `m` is coprime to `l`, then `∑ i < m, x ^ i` is a unit
in `R`. -/
theorem isUnit_sum_range_pow_of_isLocalHom (π : R →+* Q) [IsLocalHom π] (q : A →+* Q)
    {x : R} {ζ : A} {m l : ℕ} (hπx : π x = q ζ) (hζ : IsPrimitiveRoot ζ l) (hl : 1 < l)
    (hcop : m.Coprime l) :
    IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
  refine isUnit_of_map_unit π _ ?_
  simpa only [map_sum, map_pow, hπx] using (hζ.geom_sum_isUnit hl hcop).map q

/-- If a local homomorphism `π : R →+* Q` satisfies `π x = q ζ` for a primitive `l`-th root of
unity `ζ` (`1 < l`) in a domain `A`, `m` is coprime to `l`, and `c ∣ ∑ i < l, x ^ i`, then
`c * (x ^ m - 1) ∣ x ^ l - 1`. -/
theorem mul_pow_sub_one_dvd_pow_sub_one_of_isLocalHom (π : R →+* Q) [IsLocalHom π] (q : A →+* Q)
    {c x : R} {ζ : A} {m l : ℕ} (hπx : π x = q ζ) (hζ : IsPrimitiveRoot ζ l) (hl : 1 < l)
    (hcop : m.Coprime l) (hc : c ∣ ∑ i ∈ Finset.range l, x ^ i) :
    c * (x ^ m - 1) ∣ x ^ l - 1 :=
  mul_pow_sub_one_dvd_pow_sub_one hc (isUnit_sum_range_pow_of_isLocalHom π q hπx hζ hl hcop)

/-- Rational-exponent cyclotomic divisibility: for `r : Multiplicative ℚ≥0 →* R` and a non-integer
`a : ℚ≥0` (`1 < a.den`), if `π (r (1 / a.den)) = q ζ` for a primitive `a.den`-th root of unity `ζ`
in a domain `A` and `c ∣ ∑ i < a.den, r (1 / a.den) ^ i`, then `c * (r a - 1) ∣ r 1 - 1`. -/
theorem mul_apply_sub_one_dvd_apply_one_sub_one (π : R →+* Q) [IsLocalHom π] (q : A →+* Q)
    (r : Multiplicative ℚ≥0 →* R) {c : R} {ζ : A} {a : ℚ≥0} (ha : 1 < a.den)
    (hπx : π (r (.ofAdd (a.den : ℚ≥0)⁻¹)) = q ζ) (hζ : IsPrimitiveRoot ζ a.den)
    (hc : c ∣ ∑ i ∈ Finset.range a.den, r (.ofAdd (a.den : ℚ≥0)⁻¹) ^ i) :
    c * (r (.ofAdd a) - 1) ∣ r (.ofAdd 1) - 1 := by
  have hnum : r (.ofAdd (a.den : ℚ≥0)⁻¹) ^ a.num = r (.ofAdd a) := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← div_eq_mul_inv, NNRat.num_div_den]
  have hden : r (.ofAdd (a.den : ℚ≥0)⁻¹) ^ a.den = r (.ofAdd 1) := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr a.den_pos.ne')]
  rw [← hnum, ← hden]
  exact mul_pow_sub_one_dvd_pow_sub_one_of_isLocalHom π q hπx hζ ha a.coprime_num_den hc

end CommRing

namespace Perfectoid

variable {p : ℕ} [hp : Fact p.Prime]
  {A : Type*} [CommRing A] [IsDomain A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]
  {R Q : Type*} [CommRing R] [CommRing Q]

/-- Cyclotomic divisibility for rational powers of Teichmüller lifts along `ι : W(A♭) →+* R`
factoring as `π ∘ ι = q ∘ θ` for a local homomorphism `π : R →+* Q`. If `ker θ ≤ (ξ)`, `c ∣ ι ξ`,
and `(ε (1 / a.den))♯` is a primitive `a.den`-th root of unity (`1 < a.den`), then
`c * (ι [ε a] - 1) ∣ ι [ε 1] - 1`. -/
theorem mul_map_teichmuller_sub_one_dvd (ι : WittVector p (PreTilt A p) →+* R)
    (π : R →+* Q) [IsLocalHom π] (q : A →+* Q)
    (hcomm : π.comp ι = q.comp (WittVector.fontaineTheta A p))
    (ε : Multiplicative ℚ≥0 →* PreTilt A p) {ξ : WittVector p (PreTilt A p)}
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {ξ})
    {c : R} (hc : c ∣ ι ξ) {a : ℚ≥0} (ha : 1 < a.den)
    (hζ : IsPrimitiveRoot (ε (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt a.den) :
    c * (ι (WittVector.teichmuller p (ε (.ofAdd a))) - 1) ∣
      ι (WittVector.teichmuller p (ε (.ofAdd 1))) - 1 := by
  let x : WittVector p (PreTilt A p) := WittVector.teichmuller p (ε (.ofAdd (a.den : ℚ≥0)⁻¹))
  let r : Multiplicative ℚ≥0 →* R :=
    ι.toMonoidHom.comp ((WittVector.teichmuller p).comp ε)
  have hθ : WittVector.fontaineTheta A p (∑ i ∈ Finset.range a.den, x ^ i) = 0 := by
    simpa only [x, map_sum, map_pow, WittVector.fontaineTheta_teichmuller] using
      hζ.geom_sum_eq_zero ha
  have hξ_dvd : ξ ∣ ∑ i ∈ Finset.range a.den, x ^ i :=
    Ideal.mem_span_singleton.mp (hker (RingHom.mem_ker.mpr hθ))
  have hr (b : Multiplicative ℚ≥0) : r b = ι (WittVector.teichmuller p (ε b)) := rfl
  have hc_dvd : c ∣ ∑ i ∈ Finset.range a.den, r (.ofAdd (a.den : ℚ≥0)⁻¹) ^ i := by
    simpa only [hr, x, map_sum, map_pow] using hc.trans (map_dvd ι hξ_dvd)
  have hπx : π (r (.ofAdd (a.den : ℚ≥0)⁻¹)) = q (ε (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt := by
    rw [hr, ← RingHom.comp_apply, hcomm, RingHom.comp_apply, WittVector.fontaineTheta_teichmuller]
  exact mul_apply_sub_one_dvd_apply_one_sub_one π q r ha hπx hζ hc_dvd

/-- Specialization of `mul_map_teichmuller_sub_one_dvd` to `R → R ⧸ factorialDvdPowIdeal R` when
`(p : R) ∈ Ring.jacobson R`: if `p ∣ ι ξ`, then `p * (ι [ε a] - 1) ∣ ι [ε 1] - 1`. -/
theorem natCast_mul_map_teichmuller_sub_one_dvd (ι : WittVector p (PreTilt A p) →+* R)
    (hjac : (p : R) ∈ Ring.jacobson R) (q : A →+* R ⧸ factorialDvdPowIdeal R)
    (hcomm : (Ideal.Quotient.mk (factorialDvdPowIdeal R)).comp ι =
      q.comp (WittVector.fontaineTheta A p))
    (ε : Multiplicative ℚ≥0 →* PreTilt A p) {ξ : WittVector p (PreTilt A p)}
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {ξ})
    (hpξ : (p : R) ∣ ι ξ) {a : ℚ≥0} (ha : 1 < a.den)
    (hζ : IsPrimitiveRoot (ε (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt a.den) :
    (p : R) * (ι (WittVector.teichmuller p (ε (.ofAdd a))) - 1) ∣
      ι (WittVector.teichmuller p (ε (.ofAdd 1))) - 1 := by
  have : IsLocalHom (Ideal.Quotient.mk (factorialDvdPowIdeal R)) :=
    isLocalHom_mk_factorialDvdPowIdeal hp.out.ne_zero hjac
  exact mul_map_teichmuller_sub_one_dvd ι (Ideal.Quotient.mk (factorialDvdPowIdeal R)) q hcomm ε
    hker hpξ ha hζ

/-- Specialization of `natCast_mul_map_teichmuller_sub_one_dvd` to a `p`-adically complete ring `R`
(such as `A_max`): if `p ∣ ι ξ`, then `p * (ι [ε a] - 1) ∣ ι [ε 1] - 1`. -/
theorem natCast_mul_map_teichmuller_sub_one_dvd_of_isAdicComplete
    [IsAdicComplete (Ideal.span {(p : R)}) R] (ι : WittVector p (PreTilt A p) →+* R)
    (q : A →+* R ⧸ factorialDvdPowIdeal R)
    (hcomm : (Ideal.Quotient.mk (factorialDvdPowIdeal R)).comp ι =
      q.comp (WittVector.fontaineTheta A p))
    (ε : Multiplicative ℚ≥0 →* PreTilt A p) {ξ : WittVector p (PreTilt A p)}
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {ξ})
    (hpξ : (p : R) ∣ ι ξ) {a : ℚ≥0} (ha : 1 < a.den)
    (hζ : IsPrimitiveRoot (ε (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt a.den) :
    (p : R) * (ι (WittVector.teichmuller p (ε (.ofAdd a))) - 1) ∣
      ι (WittVector.teichmuller p (ε (.ofAdd 1))) - 1 :=
  natCast_mul_map_teichmuller_sub_one_dvd ι
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _)) q hcomm ε hker hpξ ha hζ

end Perfectoid

end TauCeti
