/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Ideal.Maximal
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Frobenius images of distinguished Witt vectors and units of divisors

Let `S` be a perfect ring of prime characteristic `p` and `ξ ∈ W(S)` a distinguished Witt vector.
Along any ring homomorphism `f : W(S) →+* R` to a `p`-adically complete ring `R` in which `p ∣ f ξ`
(for example `A_inf → A_max`), the Frobenius image `f (φ ξ)` is `p` times a unit of `R`. Writing
`ξ = [ξ₀] + p u` with `u ∈ W(S)ˣ`, we have `p ∣ f [ξ₀]`, hence `p² ∣ f [ξ₀]^p` since `p ≥ 2`, so
`f (φ ξ) = p (p c + f (φ u))` where `p c` lies in the Jacobson radical of `R`.

Consequently, after inverting `p` (as in `B⁺`), `φ ξ` becomes a unit. Whenever `ξ * τ = μ` and
`φ τ = μ` with a Frobenius-compatible endomorphism on `B`, every `φ^n (g • a)` for `a ∣ μ` and
a `φ`-commuting action fixing `τ` up to units divides `μ` in `B`, hence becomes a unit after
inverting `μ` (as in `B_max`).

## Main results

* `WittVector.IsDistinguished.associated_natCast_map_frobenius`: `f (φ ξ)` is `p` times a unit of
  any `p`-adically complete ring `R` with `p ∣ f ξ`.
* `WittVector.IsDistinguished.isUnit_map_frobenius`: `g (f (φ ξ))` is a unit whenever `p` is a
  unit in the target ring.
* `WittVector.dvd_map_iterate_frobenius_of_dvd`,
  `WittVector.isUnit_map_iterate_frobenius_of_dvd`,
  `WittVector.isUnit_map_iterate_frobenius_smul_of_dvd`: divisibility by `μ` and unitness of
  `φ^n (g • a)` for `a ∣ μ`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.associated_p_frobEnd_xi`,
  `New.Period.isUnit_smul_of_dvd_mu`).
-/

public section

namespace WittVector

section Distinguished

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- **Frobenius of a distinguished element is `p` times a unit.** If `ξ ∈ W(S)` is distinguished
and `f : W(S) →+* R` maps into a `p`-adically complete ring `R` with `(p : R) ∣ f ξ`, then
`f (φ ξ)` is associated to `(p : R)`. -/
theorem IsDistinguished.associated_natCast_map_frobenius {R : Type*} [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (f : WittVector p S →+* R)
    {ξ : WittVector p S} (hξ : ξ.IsDistinguished) (hdvd : (p : R) ∣ f ξ) :
    Associated (p : R) (f (frobenius ξ)) := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  set t : WittVector p S := teichmuller p (ξ.coeff 0) with ht
  have hp_teich : (p : R) ∣ f t := by
    have hsub : f t = f ξ - (p : R) * f (u : WittVector p S) := by
      rw [hu, map_add, map_mul, map_natCast, add_sub_cancel_right]
    rw [hsub]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hp2 : (p : R) ^ 2 ∣ f t ^ p :=
    (pow_dvd_pow (p : R) (Fact.out : p.Prime).two_le).trans (pow_dvd_pow_of_dvd hp_teich p)
  obtain ⟨c, hc⟩ := hp2
  set v : R := f (frobenius (u : WittVector p S))
  obtain ⟨w, hw⟩ : IsUnit v := (u.isUnit.map frobenius).map f
  have hmem : (p : R) * c ∈ Ring.jacobson R :=
    IsAdicComplete.le_jacobson (Ideal.span {(p : R)})
      (Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self (p : R)))
  have hunit : IsUnit ((p : R) * c + v) := by
    have h1 : IsUnit ((p : R) * c * ↑w⁻¹ + 1) := Ring.mem_jacobson_iff.mp hmem ↑w⁻¹
    have h2 : ((p : R) * c * ↑w⁻¹ + 1) * v = (p : R) * c + v := by
      rw [← hw, add_mul, one_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        mul_one]
    exact h2 ▸ h1.mul (hw ▸ w.isUnit)
  refine ⟨hunit.unit, ?_⟩
  rw [hu, map_add, map_mul, map_natCast, ht, frobenius_teichmuller, ← ht, map_add, map_mul,
    map_pow, map_natCast, hc, sq, mul_assoc, ← mul_add, IsUnit.unit_spec]

/-- If `ξ ∈ W(S)` is distinguished, `f : W(S) →+* R` maps into a `p`-adically complete ring with
`(p : R) ∣ f ξ`, and `g : R →+* B` sends `p` to a unit, then `g (f (φ ξ))` is a unit of `B`. -/
theorem IsDistinguished.isUnit_map_frobenius {R B : Type*} [CommRing R] [CommRing B]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (f : WittVector p S →+* R) (g : R →+* B)
    {ξ : WittVector p S} (hξ : ξ.IsDistinguished) (hdvd : (p : R) ∣ f ξ)
    (hp : IsUnit (p : B)) : IsUnit (g (f (frobenius ξ))) := by
  have hassoc := (hξ.associated_natCast_map_frobenius f hdvd).map g
  rw [map_natCast] at hassoc
  exact hassoc.isUnit_iff.mp hp

end Distinguished

section Divisors

variable {p : ℕ} [Fact p.Prime] {S B : Type*} [CommRing S] [CommRing B]

/-- If `ξ * τ = μ`, `φ τ = μ`, `φB` lifts `φ` along `h : W(S) →+* B`, and `h (φ ξ)` is a unit in
`B`, then `h (φ^[n] a) ∣ h μ` for every `n : ℕ` and `a ∣ μ`. -/
theorem dvd_map_iterate_frobenius_of_dvd (h : WittVector p S →+* B) (φB : B →+* B)
    (hφ : ∀ x : WittVector p S, φB (h x) = h (frobenius x)) {ξ τ μ : WittVector p S}
    (hμ : ξ * τ = μ) (hτ : frobenius τ = μ) (hξ : IsUnit (h (frobenius ξ))) {a : WittVector p S}
    (ha : a ∣ μ) (n : ℕ) : h (frobenius^[n] a) ∣ h μ := by
  induction n with
  | zero => exact map_dvd h ha
  | succ k ih =>
    have hstep := map_dvd φB ih
    rw [hφ, hφ, ← hμ, map_mul, hτ, map_mul] at hstep
    rw [Function.iterate_succ_apply']
    exact hξ.dvd_mul_left.mp hstep

/-- In the setting of `dvd_map_iterate_frobenius_of_dvd`, if `ι : B →+* B'` sends `h μ` to a unit,
then `ι (h (φ^[n] a))` is a unit of `B'` for every `n : ℕ` and `a ∣ μ`. -/
theorem isUnit_map_iterate_frobenius_of_dvd {B' : Type*} [CommRing B']
    (h : WittVector p S →+* B) (φB : B →+* B) (ι : B →+* B')
    (hφ : ∀ x : WittVector p S, φB (h x) = h (frobenius x)) {ξ τ μ : WittVector p S}
    (hμ : ξ * τ = μ) (hτ : frobenius τ = μ) (hξ : IsUnit (h (frobenius ξ)))
    (hμ_unit : IsUnit (ι (h μ))) {a : WittVector p S} (ha : a ∣ μ) (n : ℕ) :
    IsUnit (ι (h (frobenius^[n] a))) :=
  isUnit_of_dvd_unit (map_dvd ι (dvd_map_iterate_frobenius_of_dvd h φB hφ hμ hτ hξ ha n)) hμ_unit

/-- **Frobenius-Galois translates of divisors of `μ` are units.** If `G` acts on `W(S)` by ring
endomorphisms commuting with `φ` and preserving `τ` up to units, then for every `(n, g) ∈ ℕ × G`
and every `a ∣ μ`, `ι (h (φ^[n] (g • a)))` is a unit whenever `ι (h μ)` is a unit. -/
theorem isUnit_map_iterate_frobenius_smul_of_dvd {G B' : Type*} [Monoid G]
    [MulSemiringAction G (WittVector p S)] [CommRing B']
    (h : WittVector p S →+* B) (φB : B →+* B) (ι : B →+* B')
    (hφ : ∀ x : WittVector p S, φB (h x) = h (frobenius x))
    (hcomm : ∀ (g : G) (x : WittVector p S), g • frobenius x = frobenius (g • x))
    {ξ τ μ : WittVector p S} (hμ : ξ * τ = μ) (hτ : frobenius τ = μ)
    (hτg : ∀ g : G, Associated τ (g • τ)) (hξ : IsUnit (h (frobenius ξ)))
    (hμ_unit : IsUnit (ι (h μ))) {a : WittVector p S} (ha : a ∣ μ) (n : ℕ) (g : G) :
    IsUnit (ι (h (frobenius^[n] (g • a)))) := by
  have hga : g • a ∣ μ := by
    have h1 : g • a ∣ g • μ := map_dvd (MulSemiringAction.toRingHom G (WittVector p S) g) ha
    have h2 : g • μ ∣ μ := by
      rw [← hτ, hcomm]
      exact map_dvd frobenius (hτg g).symm.dvd
    exact h1.trans h2
  exact isUnit_map_iterate_frobenius_of_dvd h φB ι hφ hμ hτ hξ hμ_unit hga n

end Divisors

end WittVector
