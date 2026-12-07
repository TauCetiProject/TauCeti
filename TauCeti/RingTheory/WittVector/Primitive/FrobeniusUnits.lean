/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Frobenius images of distinguished Witt vectors

Let `S` be a commutative ring of prime characteristic `p` and `ξ ∈ W(S)` a distinguished Witt
vector. Along any ring homomorphism `f : W(S) →+* R` into a ring `R` with `p ∈ Ring.jacobson R`
and `(p : R) ∣ f ξ` (for example `A_inf → A_max`, where `p`-adic completeness puts `p` in the
Jacobson radical), the Frobenius image `f (φ ξ)` is `p` times a unit of `R`.

Writing `ξ = [ξ₀] + V y` with `y = ξ.shift 1` (a unit of `W(S)` since `y₀ = ξ₁` is a unit),
we have `φ ξ = [ξ₀]^p + p y` and `V(y)^p = p^(p - 1) V(y^p)`. From `p ∣ f ξ` we get
`f [ξ₀]^p ≡ (-f (V y))^p (mod p^2)` by `dvd_sub_pow_of_dvd_sub`. For `p ≥ 3` this gives
`p^2 ∣ f [ξ₀]^p`, while for `p = 2` it yields `2 (2 c + f (V(y^2) + y))` with `V(y^2) + y` still
a unit; in either case `f (φ ξ) = p (p c + v)` for a unit `v`, and `p c ∈ Ring.jacobson R` makes
`p c + v` a unit.

## Main results

* `WittVector.IsDistinguished.associated_natCast_map_frobenius`: `f (φ ξ)` is `p` times a unit of
  any ring `R` with `(p : R) ∈ Ring.jacobson R` and `(p : R) ∣ f ξ`.
* `WittVector.IsDistinguished.isUnit_map_frobenius`: `g (f (φ ξ))` is a unit whenever `p` is a
  unit in the target ring.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.associated_p_frobEnd_xi`).
-/

public section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]

/-- **Frobenius of a distinguished element is `p` times a unit.** If `ξ ∈ W(S)` is distinguished
and `f : W(S) →+* R` maps into a ring `R` with `(p : R) ∈ Ring.jacobson R` and `(p : R) ∣ f ξ`,
then `f (φ ξ)` is associated to `(p : R)`. -/
theorem IsDistinguished.associated_natCast_map_frobenius {R : Type*} [CommRing R]
    (f : WittVector p S →+* R) (hpJ : (p : R) ∈ Ring.jacobson R)
    {ξ : WittVector p S} (hξ : ξ.IsDistinguished) (hdvd : (p : R) ∣ f ξ) :
    Associated (p : R) (f (frobenius ξ)) := by
  have hp : p.Prime := Fact.out
  set y : WittVector p S := ξ.shift 1
  have hξ_eq : ξ = teichmuller p (ξ.coeff 0) + verschiebung y :=
    eq_teichmuller_add_verschiebung_shift ξ
  have hφ : f (frobenius ξ) = f (teichmuller p (ξ.coeff 0)) ^ p + (p : R) * f y := by
    conv_lhs => rw [hξ_eq]
    simp only [map_add, map_mul, map_natCast, map_pow, frobenius_teichmuller,
      frobenius_verschiebung]; ring
  have hsub : (p : R) ∣ f (teichmuller p (ξ.coeff 0)) - -f (verschiebung y) := by
    simpa only [sub_neg_eq_add, ← map_add, ← hξ_eq] using hdvd
  obtain ⟨c, hc⟩ : (p : R) ^ 2 ∣ f (teichmuller p (ξ.coeff 0)) ^ p - (-f (verschiebung y)) ^ p := by
    simpa only [pow_one] using dvd_sub_pow_of_dvd_sub hsub 1
  have hVp : f (verschiebung y) ^ p = (p : R) ^ (p - 1) * f (verschiebung (y ^ p)) := by
    simpa only [Nat.sub_add_cancel hp.one_le, map_pow, map_mul, map_natCast] using
      congrArg f (verschiebung_pow_succ y (p - 1))
  suffices ∃ (r v : R), IsUnit v ∧ f (frobenius ξ) = (p : R) * ((p : R) * r + v) by
    obtain ⟨r, v, hv, heq⟩ := this
    have huv : IsUnit ((p : R) * r + v) := by
      rw [add_comm]
      exact (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right r _ hpJ)).mpr hv
    exact ⟨huv.unit, by rw [IsUnit.unit_spec, heq]⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hvy : IsUnit (verschiebung (y ^ 2) + y) := by
      rw [isUnit_iff_isUnit_coeff_zero, add_coeff_zero, verschiebung_coeff_zero, zero_add]
      exact isUnit_iff_isUnit_coeff_zero.mp hξ.isUnit_shift_one
    refine ⟨c, f (verschiebung (y ^ 2) + y), hvy.map f, ?_⟩
    rw [hφ, sub_eq_iff_eq_add.mp hc, neg_sq, hVp, map_add]
    ring
  · obtain ⟨d, hd⟩ : (p : R) ^ 2 ∣ (-f (verschiebung y)) ^ p := by
      rw [neg_pow, hVp]
      exact Dvd.dvd.mul_left
        (dvd_mul_of_dvd_left (pow_dvd_pow (p : R) (by have := hp.two_le; omega)) _) _
    refine ⟨c + d, f y, hξ.isUnit_shift_one.map f, ?_⟩
    rw [hφ, sub_eq_iff_eq_add.mp hc, hd]
    ring

/-- If `ξ ∈ W(S)` is distinguished, `f : W(S) →+* R` maps into a ring with
`(p : R) ∈ Ring.jacobson R` and `(p : R) ∣ f ξ`, and `g : R →+* B` sends `p` to a unit, then
`g (f (φ ξ))` is a unit of `B`. -/
theorem IsDistinguished.isUnit_map_frobenius {R B : Type*} [CommRing R] [CommRing B]
    (f : WittVector p S →+* R) (g : R →+* B) (hpJ : (p : R) ∈ Ring.jacobson R)
    {ξ : WittVector p S} (hξ : ξ.IsDistinguished) (hdvd : (p : R) ∣ f ξ)
    (hp : IsUnit (p : B)) : IsUnit (g (f (frobenius ξ))) := by
  have hassoc := (hξ.associated_natCast_map_frobenius f hpJ hdvd).map g
  rw [map_natCast] at hassoc
  exact hassoc.isUnit_iff.mp hp

end WittVector
