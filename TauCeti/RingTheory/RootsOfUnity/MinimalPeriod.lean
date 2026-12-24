/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Group.Pow
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.NumberTheory.Multiplicity

/-!
# Minimal periods of primitive roots of unity and their prime powers

For a commutative monoid `M`, `q > 1` and `n > 0`, a primitive `(q ^ n - 1)`-th root of unity
`ξ : M` has minimal period `n` under `x ↦ x ^ q`. In a separably closed field in which `q = 0`,
such as an algebraically closed field of characteristic `p` with `q` a power of `p`, these roots of
unity exist, so `x ↦ x ^ q` has points of every minimal period `n > 0`.

Moreover, if `r ∣ q - 1` for every prime `r ∣ n` (and `4 ∣ q - 1` when `2 ∣ n`), then every prime
power `ξ ^ l ^ a` (`l` prime) has full minimal period `n` under `x ↦ x ^ q`, so the first `n`
iterates `(ξ ^ l ^ a) ^ q ^ i` (`0 ≤ i < n`) are pairwise distinct.

## Main results

* `IsPrimitiveRoot.minimalPeriod_pow`: `Function.minimalPeriod (· ^ q) ξ = n`.
* `IsSepClosed.exists_minimalPeriod_pow_eq`: in a separably closed field with `q = 0`, the map
  `x ↦ x ^ q` has a point of minimal period `n`, for every `n > 0`.
* `IsPrimitiveRoot.minimalPeriod_pow_prime_pow`: `Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) = n`.
* `IsPrimitiveRoot.injOn_Iio_pow_pow_prime_pow`: `(ξ ^ l ^ a) ^ q ^ i` are distinct for `i < n`.

## Attribution

Adapted from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/LocalGL/Green/LabelCharacters.lean`
(`New.injOn_Iio_pow_card_pow_of_isPrimitiveRoot`), generalized to an arbitrary commutative monoid
`M`, `q > 1`, and degree `n` whose prime factors `r` divide `q - 1` (with `4 ∣ q - 1` if `2 ∣ n`).
-/

public section

namespace IsPrimitiveRoot

/-- For `1 < q` and `n ≠ 0`, a primitive `(q ^ n - 1)`-th root of unity has minimal period `n`
under `x ↦ x ^ q`. -/
theorem minimalPeriod_pow {M : Type*} [CommMonoid M] {ξ : M} {q n : ℕ} (hq : 1 < q) (hn : n ≠ 0)
    (hξ : IsPrimitiveRoot ξ (q ^ n - 1)) : Function.minimalPeriod (· ^ q) ξ = n := by
  have hu : IsUnit ξ := hξ.isUnit (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn hq))
  refine Nat.dvd_right_iff_eq.1 fun m ↦ ?_
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd,
    hu.isPeriodicPt_pow_iff (zero_lt_one.trans hq), hξ.pow_eq_one_iff_dvd,
    Nat.pow_sub_one_dvd_pow_sub_one_iff hq]

/-- If `1 < q`, `r ∣ q - 1` for every prime `r ∣ n`, and `4 ∣ q - 1` when `2 ∣ n`, then any
prime power `ξ ^ l ^ a` (`l` prime) of a primitive `(q ^ n - 1)`-th root of unity `ξ` has minimal
period `n` under `x ↦ x ^ q`. -/
theorem minimalPeriod_pow_prime_pow {M : Type*} [CommMonoid M] {ξ : M} {q n l : ℕ} (a : ℕ)
    (hq : 1 < q) (hdvd : ∀ r, r.Prime → r ∣ n → r ∣ q - 1) (h4 : 2 ∣ n → 4 ∣ q - 1)
    (hl : l.Prime) (hξ : IsPrimitiveRoot ξ (q ^ n - 1)) :
    Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) = n := by
  have hqn_pos : 0 < q ^ n - 1 := Nat.pow_sub_one_pos_of_forall_prime_dvd hq hdvd
  have hn : n ≠ 0 := by rintro rfl; simp at hqn_pos
  have hu : IsUnit (ξ ^ l ^ a) := (hξ.isUnit hqn_pos.ne').pow (l ^ a)
  have hper_iff (k : ℕ) := hu.isPeriodicPt_pow_iff (zero_lt_one.trans hq) k
  have hd_dvd : Function.minimalPeriod (· ^ q) (ξ ^ l ^ a) ∣ n :=
    ((hper_iff n).mpr (by rw [pow_right_comm, hξ.pow_eq_one, one_pow])).minimalPeriod_dvd
  refine le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) (le_of_not_gt fun hd_lt ↦ ?_)
  -- Suppose `d < n`, and let `r = minFac (n / d)` so `d ∣ k := n / r`. Then `ξ ^ l ^ a` is
  -- periodic of period `k`, meaning `(ξ ^ (q ^ k - 1)) ^ l ^ a = 1`. Since `ξ ^ (q ^ k - 1)` has
  -- order `(q ^ n - 1) / (q ^ k - 1) = ∑ i < r, (q ^ k) ^ i`, this geometric sum divides `l ^ a`,
  -- contradicting `Nat.geom_sum_not_dvd_prime_pow`.
  set d := Function.minimalPeriod (· ^ q) (ξ ^ l ^ a)
  set r := (n / d).minFac
  have hr : r.Prime :=
    Nat.minFac_prime ((Nat.lt_div_iff_mul_lt' hd_dvd 1).mpr (by simpa using hd_lt)).ne'
  have hr_dvd_n : r ∣ n := (Nat.minFac_dvd (n / d)).trans (Nat.div_dvd_of_dvd hd_dvd)
  set k := n / r
  have hkr : k * r = n := Nat.div_mul_cancel hr_dvd_n
  have hper_k : (ξ ^ l ^ a) ^ (q ^ k - 1) = 1 := by
    obtain ⟨c, hc⟩ := Nat.minFac_dvd (n / d)
    have hd_eq : k = d * c := Nat.eq_of_mul_eq_mul_right hr.pos
      (by rw [hkr, mul_right_comm, mul_assoc, ← hc, Nat.mul_div_cancel' hd_dvd])
    exact (hper_iff k).mp (hd_eq ▸ (Function.isPeriodicPt_minimalPeriod (· ^ q) _).mul_const c)
  have hqk_gt : 1 < q ^ k := one_lt_pow₀ hq (fun hk0 ↦ hn (by rw [← hkr, hk0, zero_mul]))
  have hmod_r : q ^ k ≡ 1 [MOD r] := by
    simpa only [one_pow] using ((Nat.modEq_iff_dvd' hq.le).mpr (hdvd r hr hr_dvd_n)).symm.pow k
  have hmod_4 : r = 2 → q ^ k ≡ 1 [MOD 4] := fun hr2 ↦ by
    simpa only [one_pow] using
      ((Nat.modEq_iff_dvd' hq.le).mpr (h4 (hr2 ▸ hr_dvd_n))).symm.pow k
  have hgeom : (q ^ k - 1) * ∑ i ∈ Finset.range r, (q ^ k) ^ i = q ^ n - 1 := by
    rw [mul_comm, geom_sum_mul_of_one_le hqk_gt.le, ← pow_mul, hkr]
  have : Fact r.Prime := ⟨hr⟩
  exact Nat.geom_sum_not_dvd_prime_pow a hqk_gt hmod_r hmod_4 hl
    ((hξ.pow hqn_pos hgeom.symm).dvd_of_pow_eq_one (l ^ a) (by rw [pow_right_comm, hper_k]))

/-- If `1 < q`, `r ∣ q - 1` for every prime `r ∣ n`, and `4 ∣ q - 1` when `2 ∣ n`, then
`(ξ ^ l ^ a) ^ q ^ i` (`0 ≤ i < n`) are pairwise distinct for any primitive `(q ^ n - 1)`-th root
of unity `ξ` and prime `l`. -/
theorem injOn_Iio_pow_pow_prime_pow {M : Type*} [CommMonoid M] {ξ : M} {q n l : ℕ} (a : ℕ)
    (hq : 1 < q) (hdvd : ∀ r, r.Prime → r ∣ n → r ∣ q - 1) (h4 : 2 ∣ n → 4 ∣ q - 1)
    (hl : l.Prime) (hξ : IsPrimitiveRoot ξ (q ^ n - 1)) :
    (Set.Iio n).InjOn fun i : ℕ ↦ (ξ ^ l ^ a) ^ q ^ i := by
  simpa only [hξ.minimalPeriod_pow_prime_pow a hq hdvd h4 hl, pow_iterate] using
    Function.iterate_injOn_Iio_minimalPeriod (f := fun y : M ↦ y ^ q) (x := ξ ^ l ^ a)

end IsPrimitiveRoot

/-- In a separably closed field in which the natural number `q > 1` vanishes, the map `x ↦ x ^ q`
has a point of minimal period `n` for every `n ≠ 0`, namely a primitive `(q ^ n - 1)`-th root of
unity. -/
theorem IsSepClosed.exists_minimalPeriod_pow_eq (k : Type*) [Field k] [IsSepClosed k] {q n : ℕ}
    (hq : 1 < q) (hqk : (q : k) = 0) (hn : n ≠ 0) :
    ∃ x : k, Function.minimalPeriod (· ^ q) x = n := by
  have : NeZero ((q ^ n - 1 : ℕ) : k) := ⟨by
    rw [Nat.cast_pred (Nat.pow_pos (zero_lt_one.trans hq)), Nat.cast_pow, hqk, zero_pow hn,
      zero_sub]
    exact neg_ne_zero.2 one_ne_zero⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (q ^ n - 1)
  exact ⟨ξ, hξ.minimalPeriod_pow hq hn⟩
