/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

import TauCeti.RingTheory.WittVector.Dwork
import TauCeti.RingTheory.WittVector.Ramified.PTypical
import TauCeti.RingTheory.WittVector.Units

/-!
# Congruences for Teichmüller representatives modulo `p`

For every commutative ring `R`, this file proves three congruences modulo `p` in the `p`-typical
Witt vectors `W(R)` and in the Witt vectors `W_n(R)` of length `n`:

* `[-1] = -1` for odd `p`;
* `V(1) ≡ [-p]` modulo `p` for odd `p`;
* `[a + b] ^ p ≡ [a] ^ p + [b] ^ p` modulo `p` for every prime `p`.

The first two are proved over `ℤ` and transported along the ring homomorphism `ℤ → R`. Over `ℤ`,
every ghost component of `[-1]` and of `-1` is `-1`, because `(-1) ^ (p ^ k) = -1` for odd `p`. The
ghost components of `V(1) - [-p]` are `p` and then `p + p ^ (p ^ k)` for `k ≥ 1`. They satisfy the
ghost-component criterion `WittVector.natCast_dvd_iff_dvd_ghostComponent` for divisibility by `p`,
with `σ` the identity of `ℤ`, because `k + 2 ≤ p ^ k` for `k ≥ 1` once `p ≥ 3`. The third
congruence holds over every ring directly: `[a + b] - [a] - [b]` has zeroth Witt coordinate zero, so
it is a Verschiebung `V(c)`, and `V(c) ^ 2 = p V(c ^ 2)` by the projection formula.

The odd-prime statements fail for `p = 2`: over `ℤ`, the same criterion shows that `[-1] + 1` is not
divisible by `2` in `W_2(ℤ)` and that `V(1) - [-2]` is not divisible by `2` in `W_3(ℤ)`.

## Main results

* `WittVector.teichmuller_neg_one`, `TruncatedWittVector.teichmuller_neg_one`: `[-1] = -1` for odd
  `p`.
* `WittVector.natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast`,
  `TruncatedWittVector.natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast`: `V(1) ≡ [-p]`
  modulo `p` for odd `p`.
* `WittVector.natCast_dvd_teichmuller_add_pow_sub`,
  `TruncatedWittVector.natCast_dvd_teichmuller_add_pow_sub`: `[a + b] ^ p ≡ [a] ^ p + [b] ^ p`
  modulo `p`.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §3.1.
-/

public section

open scoped nonZeroDivisors

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

/-- **The Teichmüller representative of `-1`** is `-1` for odd `p`, over every commutative ring.
For `p = 2` this fails already in Witt vectors of length `2` over `ℤ`. -/
theorem teichmuller_neg_one (hp₂ : p ≠ 2) : teichmuller p (-1 : R) = -1 := by
  have hodd := hp.out.odd_of_ne_two hp₂
  have h : teichmuller p (-1 : ℤ) = -1 := TauCeti.WittVector.ghostMap_injective
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)) (funext fun k ↦ by
      simp [ghostMap_apply, (hodd.pow (n := k)).neg_one_pow])
  simpa using congrArg (map (Int.castRingHom R)) h

omit hp in
/-- For `p ≥ 3`, `p ^ (k + 3)` divides `(-p) ^ (p ^ (k + 1))`, since `k + 3 ≤ p ^ (k + 1)`. -/
private theorem natCast_pow_dvd_neg_natCast_pow (hp₃ : 3 ≤ p) (k : ℕ) :
    (p : ℤ) ^ (k + 3) ∣ (-(p : ℤ)) ^ p ^ (k + 1) := by
  have hle : k + 3 ≤ p ^ (k + 1) := by
    induction k with
    | zero => simpa using hp₃
    | succ k ih =>
      calc k + 1 + 3 ≤ 3 * (k + 3) := by omega
        _ ≤ p * p ^ (k + 1) := Nat.mul_le_mul hp₃ ih
        _ = p ^ (k + 1 + 1) := (pow_succ' _ _).symm
  rw [neg_pow]
  exact (pow_dvd_pow _ hle).mul_left _

/-- **`V(1) ≡ [-p]` modulo `p`.** For odd `p` and every commutative ring `R`, the Verschiebung of
`1` is congruent to the Teichmüller representative of `-p` modulo `p W(R)`. For `p = 2` this fails
in Witt vectors of length `3` over `ℤ`. -/
theorem natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast (hp₂ : p ≠ 2) :
    (p : 𝕎 R) ∣ verschiebung 1 - teichmuller p (-(p : R)) := by
  have hp₃ : 3 ≤ p := by have := hp.out.two_le; omega
  have hσ (a : ℤ) : (p : ℤ) ∣ RingHom.id ℤ a - a ^ p :=
    dvd_sub_comm.1 (Int.prime_dvd_pow_self_sub hp.out a)
  -- The ghost components of `V(1) - [-p]` over `ℤ`.
  have hw (k : ℕ) : ghostComponent (k + 1) (verschiebung 1 - teichmuller p (-(p : ℤ))) =
      p - (-(p : ℤ)) ^ p ^ (k + 1) := by
    rw [map_sub, ghostComponent_verschiebung, map_one, mul_one, ghostComponent_teichmuller]
  have h : (p : 𝕎 ℤ) ∣ verschiebung 1 - teichmuller p (-(p : ℤ)) := by
    refine (natCast_dvd_iff_dvd_ghostComponent
      (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)) (RingHom.id ℤ) hσ _).2
      ⟨by simp [ghostComponent_zero_verschiebung], fun k ↦ ?_⟩
    rcases k with _ | k
    · rw [hw, map_sub, ghostComponent_zero_verschiebung, ghostComponent_teichmuller,
        RingHom.id_apply, show p - (-(p : ℤ)) ^ p ^ (0 + 1) - (0 - (-(p : ℤ)) ^ p ^ 0) =
          -(-(p : ℤ)) ^ p ^ 1 by ring, dvd_neg]
      exact (pow_dvd_pow _ (by omega)).trans (natCast_pow_dvd_neg_natCast_pow hp₃ 0)
    · rw [hw, hw, RingHom.id_apply, sub_sub_sub_cancel_left]
      exact dvd_sub (natCast_pow_dvd_neg_natCast_pow hp₃ k)
        ((pow_dvd_pow _ (by omega)).trans (natCast_pow_dvd_neg_natCast_pow hp₃ (k + 1)))
  simpa using map_dvd (map (Int.castRingHom R)) h

/-- The product of two Verschiebungen is `p` times a Verschiebung: `V(x) V(y) = p V(x y)`. -/
private theorem verschiebung_mul_verschiebung (x y : 𝕎 R) :
    verschiebung x * verschiebung y = p * verschiebung (x * y) := by
  rw [← verschiebung_mul_frobenius, frobenius_verschiebung, ← mul_assoc, ← nsmul_eq_mul',
    map_nsmul, nsmul_eq_mul]

/-- **`[a + b] ^ p ≡ [a] ^ p + [b] ^ p` modulo `p`.** For every prime `p` and every commutative
ring `R`, the `p`-th powers of Teichmüller representatives are additive modulo `p W(R)`. -/
theorem natCast_dvd_teichmuller_add_pow_sub (a b : R) :
    (p : 𝕎 R) ∣ teichmuller p (a + b) ^ p - (teichmuller p a ^ p + teichmuller p b ^ p) := by
  -- `[a + b] - [a] - [b]` has zeroth Witt coordinate `0`, so it is a Verschiebung `V(c)`.
  obtain ⟨c, hc⟩ : ∃ c, teichmuller p (a + b) =
      teichmuller p a + teichmuller p b + verschiebung c := by
    have h := eq_teichmuller_add_verschiebung_shift
      (teichmuller p (a + b) - teichmuller p a - teichmuller p b)
    rw [sub_coeff_zero, sub_coeff_zero, teichmuller_coeff_zero, teichmuller_coeff_zero,
      teichmuller_coeff_zero, add_sub_cancel_left, sub_self, teichmuller_zero, zero_add] at h
    exact ⟨_, by rw [← h]; ring⟩
  have hV : (p : 𝕎 R) ∣ verschiebung c ^ p :=
    (Dvd.intro _ (by rw [sq, verschiebung_mul_verschiebung])).trans (pow_dvd_pow _ hp.out.two_le)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (teichmuller p a + teichmuller p b)
    (verschiebung c)
  obtain ⟨s, hs⟩ := exists_add_pow_prime_eq hp.out (teichmuller p a) (teichmuller p b)
  rw [hc, hr, hs, show ∀ x y z w u : 𝕎 R, x + y + z + w + u - (x + y) = z + w + u by
    intros; ring]
  exact (((dvd_mul_right _ _).mul_right _).mul_right _).add hV |>.add
    (((dvd_mul_right _ _).mul_right _).mul_right _)

end WittVector

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {n : ℕ}

/-- **The Teichmüller representative of `-1`** in Witt vectors of length `n` is `-1` for odd `p`. -/
theorem teichmuller_neg_one (hp₂ : p ≠ 2) : teichmuller p n (-1 : R) = -1 := by
  rw [← wittVector_truncate_teichmuller, WittVector.teichmuller_neg_one hp₂, map_neg, map_one]

/-- **`V(1) ≡ [-p]` modulo `p`** in Witt vectors of length `n + 1`, for odd `p` and every
commutative ring `R`. -/
theorem natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast (hp₂ : p ≠ 2) :
    (p : TruncatedWittVector p (n + 1) R) ∣
      verschiebung n 1 - teichmuller p (n + 1) (-(p : R)) := by
  have h := map_dvd (WittVector.truncate (n + 1))
    (WittVector.natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast (R := R) hp₂)
  rwa [map_natCast, map_sub, wittVector_truncate_teichmuller, ← verschiebung_wittVector_truncate,
    map_one] at h

/-- **`[a + b] ^ p ≡ [a] ^ p + [b] ^ p` modulo `p`** in Witt vectors of length `n`, for every prime
`p` and every commutative ring `R`. -/
theorem natCast_dvd_teichmuller_add_pow_sub (a b : R) :
    (p : TruncatedWittVector p n R) ∣
      teichmuller p n (a + b) ^ p - (teichmuller p n a ^ p + teichmuller p n b ^ p) := by
  have h := map_dvd (WittVector.truncate n)
    (WittVector.natCast_dvd_teichmuller_add_pow_sub (p := p) a b)
  rwa [map_natCast, map_sub, map_add (WittVector.truncate n), map_pow, map_pow, map_pow,
    wittVector_truncate_teichmuller, wittVector_truncate_teichmuller,
    wittVector_truncate_teichmuller] at h

end TruncatedWittVector
