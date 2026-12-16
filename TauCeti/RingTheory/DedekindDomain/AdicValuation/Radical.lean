/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal

/-!
# Ramification of radicals in extensions of Dedekind domains

Let `R ⊆ B` be Dedekind domains with fraction fields `K ⊆ L`, and let `w` be a height-one prime of
`B` over the height-one prime `v` of `R`. If an element `b` of `K` whose order at `v` is prime to
`n` becomes an `n`-th power in `L`, then `n` divides the ramification index of `w` over `R`: the
order of `b` at `w` is `e(w ∣ v)` times its order at `v`, and it is divisible by `n`.

If moreover `[L : K] ≤ n`, as for `L = K(ⁿ√b)`, there is no room for anything else: `w` is the only
prime above `v`, it is totally ramified, and the local degree `[L_w : K_v]` is `n`. This holds for
every `n`, including multiples of the residue characteristic, so it produces extensions with full
local degree at prescribed primes.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.dvd_ramificationIdx_of_pow_eq`: `n` divides `e(w ∣ v)` if an
  element of `K` of order prime to `n` at `v` is an `n`-th power in `L`.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_of_pow_eq`: if moreover
  `[L : K] ≤ n`, then `[L_w : K_v] = n`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §§6–7.
* J.-P. Serre, *Local Fields*, Chapter I, §6.
-/

public section

open scoped AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

/-- **Adjoining an `n`-th root of an element of order prime to `n` ramifies.** If `b ∈ K` has
order prime to `n` at `v` and its image in `L` is an `n`-th power, then `n` divides the
ramification index of every prime `w` of `B` above `v`. -/
theorem dvd_ramificationIdx_of_pow_eq {n : ℕ} {b : K} {m : ℤ}
    (hb : v.valuation K b = WithZero.exp m) (hm : IsCoprime (n : ℤ) m) {y : L}
    (hy : y ^ n = algebraMap K L b) : n ∣ w.asIdeal.ramificationIdx R := by
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  have h := valuation_liesOver (K := K) L v w b
  rw [← hy, map_pow, hb] at h
  -- For `n = 0` the element `b` is `1`, of order `0`, which is not prime to `0`.
  have hn : n ≠ 0 := by
    rintro rfl
    obtain rfl : b = 1 := (algebraMap K L).injective (by rw [← hy, pow_zero, map_one])
    rw [map_one, ← WithZero.exp_zero, WithZero.exp_inj] at hb
    exact not_isCoprime_zero_zero (hb ▸ hm)
  -- The order `k` of `y` at `w` satisfies `e(w ∣ v) * m = n * k`.
  have hy0 : w.valuation L y ≠ 0 := fun h0 ↦
    pow_ne_zero (w.asIdeal.ramificationIdx R) (WithZero.exp_ne_zero (a := m))
      (by rw [h, h0, zero_pow hn])
  rw [← WithZero.exp_log hy0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj] at h
  exact Int.natCast_dvd_natCast.1 (hm.dvd_of_dvd_mul_right ⟨_, by simpa using h⟩)

/-- **An `n`-th root of an element of order prime to `n` has full local degree.** If `b ∈ K` has
order prime to `n` at `v`, its image in `L` is an `n`-th power and `[L : K] ≤ n`, then the local
degree `[L_w : K_v]` is `n` at every prime `w` of `B` above `v`. -/
theorem finrank_adicCompletion_eq_of_pow_eq [Module.Finite R B] {n : ℕ} {b : K} {m : ℤ}
    (hb : v.valuation K b = WithZero.exp m) (hm : IsCoprime (n : ℤ) m) {y : L}
    (hy : y ^ n = algebraMap K L b) (hn : Module.finrank K L ≤ n) :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) = n := by
  have hdvd : n ∣ Module.finrank (v.adicCompletion K) (w.adicCompletion L) :=
    v.finrank_adicCompletion_of_finite (K := K) (L := L) w ▸
      (dvd_ramificationIdx_of_pow_eq v w hb hm hy).mul_right _
  exact ((v.finrank_adicCompletion_le_finrank w).trans hn).antisymm
    (Nat.le_of_dvd Module.finrank_pos hdvd)

end IsDedekindDomain.HeightOneSpectrum
