/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import Mathlib.Data.Nat.Choose.Dvd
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
`f [ξ₀]^p ≡ (-f (V y))^p (mod p^2)`. For `p ≥ 3` this gives `p^2 ∣ f [ξ₀]^p`, while for `p = 2`
it yields `2 (2 c + f (V(y^2) + y))` with `V(y^2) + y` still a unit; in either case
`f (φ ξ) = p (p c + v)` for a unit `v`, and `p c ∈ Ring.jacobson R` makes `p c + v` a unit.

## Main results

* `WittVector.verschiebung_pow_succ`: `V(y)^(n + 1) = p^n * V(y^(n + 1))` in `W(S)`.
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

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

/-- Powers of a Verschiebung image satisfy `V(y)^(n + 1) = p^n * V(y^(n + 1))`. -/
theorem verschiebung_pow_succ (y : WittVector p S) (n : ℕ) :
    verschiebung y ^ (n + 1) = (p : WittVector p S) ^ n * verschiebung (y ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_assoc]
    have hmul : verschiebung (y ^ (k + 1)) * verschiebung y =
        (p : WittVector p S) * verschiebung (y ^ (k + 2)) := by
      have harg :
          y ^ (k + 1) * (y * (p : WittVector p S)) = (p : WittVector p S) * y ^ (k + 2) := by
        ring
      rw [← verschiebung_mul_frobenius, frobenius_verschiebung, harg, ← nsmul_eq_mul, map_nsmul,
        nsmul_eq_mul]
    rw [hmul]; ring

variable [CharP S p]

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
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨c, hc⟩ : (p : R) ^ 2 ∣ f (teichmuller p (ξ.coeff 0)) ^ p - (-f (verschiebung y)) ^ p := by
    have hft : f (teichmuller p (ξ.coeff 0)) = (p : R) * q + -f (verschiebung y) := by
      have := congrArg f hξ_eq; rw [map_add, hq] at this; linear_combination -this
    rw [hft, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    refine Finset.dvd_sum fun k hk ↦ ?_
    by_cases hkp : k + 1 = p
    · rw [hkp, mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow (p : R) hp.two_le) _) _) _
    · rw [sq, mul_assoc]
      exact mul_dvd_mul (pow_succ ((p : R) * q) k ▸ dvd_mul_of_dvd_right (dvd_mul_right _ q) _)
        (dvd_mul_of_dvd_right (Nat.cast_dvd_cast (hp.dvd_choose_self (Nat.succ_ne_zero k)
          (Nat.lt_of_le_of_ne (Finset.mem_range.mp hk) hkp))) _)
  have hVp : f (verschiebung y) ^ p = (p : R) ^ (p - 1) * f (verschiebung (y ^ p)) := by
    simpa only [Nat.sub_add_cancel hp.one_le, map_pow, map_mul, map_natCast] using
      congrArg f (verschiebung_pow_succ y (p - 1))
  suffices ∃ (r v : R), IsUnit v ∧ f (frobenius ξ) = (p : R) * ((p : R) * r + v) by
    obtain ⟨r, v, hv, heq⟩ := this
    exact ⟨(add_comm v _ ▸ (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson
      (Ideal.mul_mem_right r _ hpJ)).mpr hv).unit, by rw [IsUnit.unit_spec, heq]⟩
  by_cases hp2 : p = 2
  · refine ⟨c, f (verschiebung (y ^ 2) + y), (isUnit_iff_isUnit_coeff_zero.mpr (by
      simpa [add_coeff_zero, verschiebung_coeff_zero, y, shift_coeff] using
        isDistinguished_iff.mp hξ)).map f, ?_⟩
    rw [hφ, sub_eq_iff_eq_add.mp hc, Even.neg_pow (hp2 ▸ even_two), hVp,
      (by omega : p - 1 = 1), pow_one, congrArg (y ^ ·) hp2, map_add]; ring
  · obtain ⟨d, hd⟩ : (p : R) ^ 2 ∣ (-f (verschiebung y)) ^ p :=
      neg_pow (f (verschiebung y)) p ▸ hVp ▸ dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (pow_dvd_pow (p : R) (by have := hp.two_le; omega)) _) _
    refine ⟨c + d, f y, (isUnit_iff_isUnit_coeff_zero.mpr (by
      simpa [y, shift_coeff] using isDistinguished_iff.mp hξ)).map f, ?_⟩
    rw [hφ, sub_eq_iff_eq_add.mp hc, hd]; ring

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
