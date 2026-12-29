/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import TauCeti.RingTheory.Perfect.Localization
import TauCeti.RingTheory.Perfectoid.Integral.Reduced
import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.Valuation.ValuationRing.AdicComplete
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Localizations of integral perfectoid valuation rings

Let `V` be a valuation ring which is integral perfectoid, and let `𝔮` be a prime of `V`, nonzero
when `p ≠ 0` in `V`. Then the localization `V_𝔮` is integral perfectoid; it is a valuation ring by
`TauCeti.ValuationRing.of_isLocalization`.

If `p = 0` in `V`, then `V` is a perfect ring, and so is every localization of it. Otherwise
`V` is complete for some nonzero `π` with `π ^ p ∣ p`, and `π ∈ 𝔮` because `𝔮 ≠ 0` and `V` is
`π`-adically separated. Then `V_𝔮` is `π`-adically complete, `π` is a nonzerodivisor of the
domain `V_𝔮`, and relative Frobenius `V_𝔮 ⧸ π → V_𝔮 ⧸ π ^ p` is bijective:

* it is surjective because it is on `V` and `π ∈ 𝔮`
  (`TauCeti.frobeniusModPow_surjective_of_isLocalization_atPrime`);
* it is injective because the valuation ring `V_𝔮` is integrally closed, so that `π ^ p ∣ y ^ p`
  forces `π ∣ y`.

Bhatt–Morrow–Scholze's criterion (`IsIntegralPerfectoid.of_bijective_frobeniusModPow`) concludes.

The zero prime must be excluded when `p ≠ 0`: then `V_0` is the fraction field of `V`, in which `p`
is a unit, and a nonzero ring in which `p` is a unit is not `p`-adically separated. In an integral
perfectoid valuation ring `V` with `p ≠ 0`, which is `π`-adically separated with `π ^ p ∣ p`, the
nonzero primes are those containing `p`, and the smallest of them, `√(pV)`, gives the rank-one
localization of `V`.

An integral perfectoid ring with total divisibility is reduced, hence a domain as soon as it is
nontrivial. If it is separated for a nonzero element `ϖ`, inverting `ϖ` gives its fraction field.

## Main results

* `TauCeti.Perfectoid.IsIntegralPerfectoid.of_isLocalization_atPrime`: the localization of an
  integral perfectoid valuation ring at a prime, nonzero unless `p = 0`, is integral perfectoid.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_isDomain_isLocalization_away_fractionRing`: an
  integral perfectoid valuation ring that is `ϖ`-adically separated for some `ϖ ≠ 0` is a domain,
  and inverting `ϖ` gives its fraction field.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, proof of Proposition 2.1.9, third
  paragraph.
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemma 3.10.
-/

public section

open Ideal

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [IsIntegralPerfectoid p V]

/-- **Localizations of integral perfectoid valuation rings.** Let `V` be an integral perfectoid
valuation ring and `𝔮` a prime of `V` which is nonzero unless `p = 0` in `V`. Then the
localization of `V` at `𝔮` is integral perfectoid. -/
theorem of_isLocalization_atPrime (q : Ideal V) [q.IsPrime] (hq : (p : V) = 0 ∨ q ≠ ⊥)
    (S : Type*) [CommRing S] [Algebra V S] [IsLocalization.AtPrime S q] :
    IsIntegralPerfectoid p S := by
  have hp := (Fact.out : p.Prime)
  have : IsDomain S := IsLocalization.isDomain_of_atPrime S q
  by_cases hp0 : (p : V) = 0
  · -- In characteristic `p`, `V` is perfect, hence so is its localization.
    have := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    have := (CharP.charP_iff_prime_eq_zero hp).mpr
      (by rw [← map_natCast (algebraMap V S), hp0, map_zero] : (p : S) = 0)
    have := perfectRing (p := p) (A := V)
    have := IsLocalization.perfectRing p q.primeCompl S
    exact of_perfectRing p S
  obtain ⟨π, hπp, hπc⟩ := exists_adic_element (p := p) (A := V)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero, zero_dvd_iff] at hπp
    exact hp0 hπp
  have hπq : π ∈ q := PreValuationRing.mem_of_isHausdorff_of_ne_bot (hq.resolve_left hp0)
  have := ValuationRing.isAdicComplete_of_isLocalization_atPrime hπq S
  have : _root_.ValuationRing S := ValuationRing.of_isLocalization q.primeCompl S
  have hdvd : algebraMap V S π ^ p ∣ (p : S) := by
    simpa only [map_pow, map_natCast] using map_dvd (algebraMap V S) hπp
  refine of_bijective_frobeniusModPow (hdvd := hdvd) (mem_nonZeroDivisors_of_ne_zero
    ((map_ne_zero_iff _ (IsLocalization.injective S q.primeCompl_le_nonZeroDivisors)).mpr hπ0))
    ⟨(frobeniusModPow_injective_iff hdvd).mpr fun _ ↦
      (IsIntegrallyClosed.pow_dvd_pow_iff hp.ne_zero).mp,
      frobeniusModPow_surjective_of_isLocalization_atPrime hπp (frobeniusModPow_surjective hπp)
        hπq hdvd⟩

/-- Let `V` be an integral perfectoid ring with total divisibility, separated for the `ϖ`-adic
topology of a nonzero element `ϖ`. Then `V` is a domain and `V[1/ϖ]` is its fraction field. -/
theorem exists_isDomain_isLocalization_away_fractionRing (p : ℕ) [Fact p.Prime] {V : Type*}
    [CommRing V] [PreValuationRing V] [IsIntegralPerfectoid p V] {ϖ : V} (hϖ : ϖ ≠ 0)
    [IsHausdorff (span {ϖ}) V] : ∃ _ : IsDomain V, IsLocalization.Away ϖ (FractionRing V) :=
  have := nontrivial_of_ne _ _ hϖ
  have := isReduced p (A := V)
  have := PreValuationRing.isDomain_of_isReduced V
  ⟨this, PreValuationRing.isLocalization_away_of_isFractionRing hϖ (FractionRing V)⟩

end TauCeti.Perfectoid.IsIntegralPerfectoid
