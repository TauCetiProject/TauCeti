/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Linear

/-!
# Coordinates of the principal divided power envelope modulo p

In an algebra with `p = ξ^p = 0`, a sequence satisfying
`ξ yₙ = (n+1) yₙ₊₁` can be prescribed arbitrarily on indices divisible by `p`.
Between consecutive such indices the intervening factors are units, and
nilpotence of `ξ` gives the relation across each multiple of `p`.
-/

public noncomputable section

open RingTheory.Sequence

namespace TauCeti.periodPDEnvelope

variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [CommRing E]

section Recurrence

variable (p) (x : E) (z : ℕ → E)

/-- Extend the prescribed values between multiples of `p` by the recurrence. -/
private def extend : ℕ → E
  | 0 => z 0
  | n + 1 => if p ∣ n + 1 then z ((n + 1) / p)
    else Ring.inverse ((n : E) + 1) * (x * extend n)

private theorem extend_mul (k : ℕ) : extend p x z (k * p) = z k := by
  have he : ∀ n, p ∣ n → extend p x z n = z (n / p) := by
    rintro (_ | n) h
    · simp [extend]
    · rw [extend, ite_eq_left h]
  rw [he _ (dvd_mul_left _ _), Nat.mul_div_cancel _ hp.out.pos]

variable {p x} (hx : x ^ p = 0)

include hx in
private theorem pow_mul_extend (n : ℕ) :
    x ^ (p - n % p) * extend p x z n = 0 := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    by_cases hn : p ∣ n + 1
    · rw [Nat.mod_eq_zero_of_dvd hn, Nat.sub_zero, hx, zero_mul]
    have hlt : n % p + 1 < p := by
      have h := Nat.mod_lt n hp.out.pos
      by_contra! hc
      apply hn
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_add_mod, show n % p + 1 = p by omega, Nat.mod_self]
    rw [extend, ite_eq_right hn, ← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt, mul_left_comm,
      ← mul_assoc (x ^ _), ← pow_succ, show p - (n % p + 1) + 1 = p - n % p by omega,
      ih, mul_zero]

include hx in
private theorem extend_relation (he : (p : E) = 0) (n : ℕ) :
    x * extend p x z n = (n + 1) * extend p x z (n + 1) := by
  by_cases hn : p ∣ n + 1
  · have hn' : n % p + 1 = p := by
      have h := Nat.mod_lt n hp.out.pos
      by_contra hc
      have hm := Nat.mod_eq_zero_of_dvd hn
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show n % p + 1 < p by omega)] at hm
      omega
    have hz : (n : E) + 1 = 0 := by
      rw [← Nat.cast_one (R := E), ← Nat.cast_add]
      obtain ⟨k, hk⟩ := hn
      rw [hk, Nat.cast_mul, he, zero_mul]
    rw [hz, zero_mul]
    simpa only [show p - n % p = 1 by omega, pow_one] using pow_mul_extend z hx n
  have hu : IsUnit ((n : E) + 1) := by
    have hc := (hp.out.coprime_iff_not_dvd.mpr hn).isCoprime.map (Int.castRingHom E)
    simpa only [map_natCast, he, map_add, map_one, isCoprime_zero_left, Nat.cast_add,
      Nat.cast_one] using hc
  rw [extend, ite_eq_right hn, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

end Recurrence

variable {A : Type*} [CommRing A] [Algebra ℤ_[p] A] {ξ : A}
  (h : IsWeaklyRegular A [(p : A), ξ]) [Algebra A E] (he : (p : E) = 0)
  (hx : algebraMap A E ξ ^ p = 0) (z : ℕ → E)

/-- The linear functional with prescribed values at the divided powers indexed
by multiples of `p`. -/
def linearLiftMod : periodPDEnvelope p A ξ →ₗ[A] E :=
  linearLift h _ (extend_relation z hx he)

@[simp]
theorem linearLiftMod_dp_mul (k : ℕ) :
    linearLiftMod h he hx z (dp p A ξ (k * p)) = z k := by
  rw [linearLiftMod, linearLift_dp, extend_mul]

end TauCeti.periodPDEnvelope
