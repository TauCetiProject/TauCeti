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

import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Cyclotomic divisibility for rational powers of Teichmüller lifts

In the `p`-adic Hodge theory setting, for a `p`-adically complete domain `A` with
`¬IsUnit (p : A)`, a ring map `ι : W(A♭) →+* R`, and a local homomorphism `π : R →+* Q` satisfying
`π ∘ ι = q ∘ θ` for Fontaine's map `θ : W(A♭) →+* A` with `ker θ ≤ (ξ)`, any divisor `c` of `ι ξ`
gives `c * (ι [ε a] - 1) ∣ ι [ε 1] - 1` whenever `(ε (1 / a.den))♯` is a primitive `a.den`-th root
of unity (`1 < a.den`). Specializing `π` to `R → R ⧸ factorialDvdPowIdeal R` when
`(p : R) ∈ Ring.jacobson R` (in particular when `R` is `p`-adically complete, such as `A_max`) and
`c = p` yields `p * (ι [ε a] - 1) ∣ ι [ε 1] - 1`.

## Main results

* `RingHom.mul_map_teichmuller_sub_one_dvd`: cyclotomic divisibility for rational powers of
  Teichmüller lifts along `ι : W(A♭) →+* R` factoring through Fontaine's map `θ`.
* `RingHom.natCast_mul_map_teichmuller_sub_one_dvd`,
  `RingHom.natCast_mul_map_teichmuller_sub_one_dvd_of_isAdicComplete`: specializations to the
  divided-power quotient `R → R ⧸ factorialDvdPowIdeal R`.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
(`New.Variety.CrysPeriodAlgebra.p_mul_teichmuller_sub_one_dvd`).
-/

public section

namespace RingHom

section Perfectoid

variable {p : ℕ} [hp : Fact p.Prime]
  {A : Type*} [CommRing A] [IsDomain A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]
  {R : Type*} [CommRing R]

/-- Cyclotomic divisibility for rational powers of Teichmüller lifts along `ι : W(A♭) →+* R`
factoring as `π ∘ ι = q ∘ θ` for a local homomorphism `π : R →+* Q`. If `ker θ ≤ (ξ)`, `c ∣ ι ξ`,
and `(ε (1 / a.den))♯` is a primitive `a.den`-th root of unity (`1 < a.den`), then
`c * (ι [ε a] - 1) ∣ ι [ε 1] - 1`. -/
theorem mul_map_teichmuller_sub_one_dvd {Q : Type*} [Semiring Q]
    (ι : WittVector p (PreTilt A p) →+* R) (π : R →+* Q) [IsLocalHom π] (q : A →+* Q)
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
  exact π.mul_apply_ofAdd_sub_one_dvd_apply_ofAdd_one_sub_one q r ha hπx hζ hc_dvd

/-- Specialization of `RingHom.mul_map_teichmuller_sub_one_dvd` to
`R → R ⧸ factorialDvdPowIdeal R` when `(p : R) ∈ Ring.jacobson R`: if `p ∣ ι ξ`, then
`p * (ι [ε a] - 1) ∣ ι [ε 1] - 1`. -/
theorem natCast_mul_map_teichmuller_sub_one_dvd (ι : WittVector p (PreTilt A p) →+* R)
    (hjac : (p : R) ∈ Ring.jacobson R) (q : A →+* R ⧸ TauCeti.factorialDvdPowIdeal R)
    (hcomm : (Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal R)).comp ι =
      q.comp (WittVector.fontaineTheta A p))
    (ε : Multiplicative ℚ≥0 →* PreTilt A p) {ξ : WittVector p (PreTilt A p)}
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {ξ})
    (hpξ : (p : R) ∣ ι ξ) {a : ℚ≥0} (ha : 1 < a.den)
    (hζ : IsPrimitiveRoot (ε (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt a.den) :
    (p : R) * (ι (WittVector.teichmuller p (ε (.ofAdd a))) - 1) ∣
      ι (WittVector.teichmuller p (ε (.ofAdd 1))) - 1 := by
  have : IsLocalHom (Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal R)) :=
    TauCeti.isLocalHom_mk_factorialDvdPowIdeal hp.out.ne_zero hjac
  exact ι.mul_map_teichmuller_sub_one_dvd (Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal R)) q
    hcomm ε hker hpξ ha hζ

/-- Specialization of `RingHom.natCast_mul_map_teichmuller_sub_one_dvd` to a `p`-adically complete
ring `R` (such as `A_max`): if `p ∣ ι ξ`, then `p * (ι [ε a] - 1) ∣ ι [ε 1] - 1`. -/
theorem natCast_mul_map_teichmuller_sub_one_dvd_of_isAdicComplete
    [IsAdicComplete (Ideal.span {(p : R)}) R] (ι : WittVector p (PreTilt A p) →+* R)
    (q : A →+* R ⧸ TauCeti.factorialDvdPowIdeal R)
    (hcomm : (Ideal.Quotient.mk (TauCeti.factorialDvdPowIdeal R)).comp ι =
      q.comp (WittVector.fontaineTheta A p))
    (ε : Multiplicative ℚ≥0 →* PreTilt A p) {ξ : WittVector p (PreTilt A p)}
    (hker : RingHom.ker (WittVector.fontaineTheta A p) ≤ Ideal.span {ξ})
    (hpξ : (p : R) ∣ ι ξ) {a : ℚ≥0} (ha : 1 < a.den)
    (hζ : IsPrimitiveRoot (ε (.ofAdd (a.den : ℚ≥0)⁻¹)).untilt a.den) :
    (p : R) * (ι (WittVector.teichmuller p (ε (.ofAdd a))) - 1) ∣
      ι (WittVector.teichmuller p (ε (.ofAdd 1))) - 1 :=
  ι.natCast_mul_map_teichmuller_sub_one_dvd
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _)) q hcomm ε hker hpξ ha hζ

end Perfectoid

end RingHom
