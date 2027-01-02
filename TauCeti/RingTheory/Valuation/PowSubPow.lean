/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Algebra.Order.Ring.IsPowMul
import TauCeti.RingTheory.Valuation.Basic

/-!
# The valuation of a difference of powers

For a valuation `v` on a ring and elements `x`, `y` with `v x ≤ c` and `v y ≤ c`, the identity
`x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y`, which needs no
commutativity, and the ultrametric inequality give

`v (x ^ n - y ^ n) ≤ v (x - y) * c ^ (n - 1)`.

This estimate controls the nonlinear terms of a power series on sufficiently deep inputs; for
instance, it shows that the logarithm is an isometry on the deep units of a local field. For
elements of valuation one it extends to every integer exponent (`Valuation.map_zpow_sub_zpow_le`).

The exact formulas here say that the `n`-th power of a principal unit `1 + x` with
`v x < v n` has distance `v n * v x` from one, so that powers whose exponent has valuation one
preserve the distance of a principal unit from one (natural powers over any ring, integer powers
over any division ring). Conversely, the distance of `x ^ n` from one bounds that of `x` once `x`
is close enough to one. The formulas also compute differences of integer powers in a field after
translation by an element of smaller valuation. These give the displacement orders of explicit
uniformizers in wildly ramified Artin--Schreier extensions. Finally, for `1 < q` the value of
`x ^ q - x` is `v x` when `v x < 1` and `v x ^ q` when `1 < v x`.

Over a commutative ring, for a prime `p` and `v (y - 1) ≤ 1`, the binomial coefficients of
`y ^ p = (1 + (y - 1)) ^ p` give `v (y ^ p - 1 - (y - 1) ^ p) ≤ v p * v (y - 1)`
(`Valuation.map_pow_sub_one_sub_pow_le`). So, for every `y`, `v (y ^ p - 1)` is at most the larger
of `v p * v (y - 1)` and `v (y - 1) ^ p` (`Valuation.map_pow_sub_one_le_max_of_prime`), and it is
equal to the second if `v p < v (y - 1) ^ (p - 1)`
(`Valuation.map_pow_sub_one_eq_pow_of_prime_of_lt`).

Over a commutative ring, for a prime `p` with `v p < 1`, `w < p`, `v y ^ p ≤ v p ^ w`,
`v d ≤ D`, `D ≠ 0` and `D ^ (p - 1) < v p ^ w`, `Valuation.map_add_pow_sub_pow_lt` gives the
estimate `v ((y + d) ^ p - y ^ p) < v p ^ w * D`, so `x ↦ x ^ p / (-p) ^ w` contracts small
differences.
-/

public section

namespace Valuation

section Ring

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]

/-- If `v x ≤ c` and `v y ≤ c`, then `v (x ^ n - y ^ n) ≤ v (x - y) * c ^ (n - 1)`. -/
theorem map_pow_sub_pow_le (v : Valuation R Γ₀) {x y : R} {c : Γ₀} (hx : v x ≤ c)
    (hy : v y ≤ c) (n : ℕ) :
    v (x ^ n - y ^ n) ≤ v (x - y) * c ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    simp only [Nat.add_sub_cancel] at ih ⊢
    -- `x ^ (n + 2) - y ^ (n + 2) = x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y`
    -- holds without `x` and `y` commuting.
    have heq : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) =
        x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y := by
      rw [pow_succ x (n + 1), pow_succ y (n + 1), mul_sub, sub_mul]
      abel
    rw [heq]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow, mul_comm]
      gcongr
      exact zero_le
    · rw [map_mul, pow_succ c, ← mul_assoc]
      gcongr

/-- If `v x ≤ 1`, then `v (x ^ n - 1) ≤ v (x - 1)` for every `n : ℕ`. -/
theorem map_pow_sub_one_le (v : Valuation R Γ₀) {x : R} (hx : v x ≤ 1) (n : ℕ) :
    v (x ^ n - 1) ≤ v (x - 1) := by
  simpa only [one_pow, mul_one] using v.map_pow_sub_pow_le (y := 1) hx v.map_one.le n

/-- **The distance from one of a power of a principal unit.** If `v x < v n`, raising `1 + x` to
the `n`-th power multiplies its distance from one by `v n`. -/
theorem map_one_add_pow_sub_one_of_lt (v : Valuation R Γ₀) {x : R} {n : ℕ}
    (hx : v x < v (n : R)) : v ((1 + x) ^ n - 1) = v (n : R) * v x := by
  have ha : v (1 + x) = 1 := v.map_one_add_of_lt (hx.trans_le (v.map_natCast_le_one n))
  -- `(1 + x) ^ i - 1 = (∑ j < i, (1 + x) ^ j) * x`, where each `(1 + x) ^ j` has valuation one.
  have hgeom (i : ℕ) : (1 + x) ^ i - 1 = (∑ j ∈ Finset.range i, (1 + x) ^ j) * x := by
    rw [← geom_sum_mul, add_sub_cancel_left]
  have hsum : v ((∑ i ∈ Finset.range n, (1 + x) ^ i) - (n : R)) ≤ v x := by
    have hcast : (∑ i ∈ Finset.range n, (1 + x) ^ i) - (n : R) =
        ∑ i ∈ Finset.range n, ((1 + x) ^ i - 1) := by
      simp [Finset.sum_sub_distrib]
    rw [hcast]
    refine v.map_sum_le fun i _ ↦ ?_
    rw [hgeom, map_mul]
    exact mul_le_of_le_one_left' (v.map_sum_le fun j _ ↦ by simp [ha])
  have hs : v (∑ i ∈ Finset.range n, (1 + x) ^ i) = v (n : R) := by
    simpa using v.map_add_eq_of_lt_left (hsum.trans_lt hx)
  rw [hgeom, map_mul, hs]

/-- Raising a principal unit to a natural power of valuation one preserves its distance
from one. -/
@[simp] theorem map_one_add_pow_sub_one (v : Valuation R Γ₀) {x : R} (hx : v x < 1)
    (n : ℕ) (hn : v (n : R) = 1) : v ((1 + x) ^ n - 1) = v x := by
  rw [v.map_one_add_pow_sub_one_of_lt (hx.trans_eq hn.symm), hn, one_mul]

/-- If `1 < q` and `v t < 1`, then `t ^ q - t` has the value of `t`. -/
theorem map_pow_sub_self_of_lt_one (v : Valuation R Γ₀) {q : ℕ} (hq : 1 < q) {t : R}
    (ht : v t < 1) : v (t ^ q - t) = v t := by
  rw [(MulHomClass.isPowMul v).apply_pow_sub_self v.map_add zero_le v.map_neg hq ht.ne,
    max_eq_right (pow_le_of_le_one zero_le ht.le (Nat.ne_zero_of_lt hq))]

/-- If `1 < q` and `1 < v x`, then `x ^ q - x` has the value `v x ^ q`. -/
theorem map_pow_sub_self_of_one_lt (v : Valuation R Γ₀) {x : R} {q : ℕ} (hq : 1 < q)
    (hx : 1 < v x) : v (x ^ q - x) = v x ^ q := by
  rw [(MulHomClass.isPowMul v).apply_pow_sub_self v.map_add zero_le v.map_neg hq hx.ne',
    max_eq_left (le_self_pow₀ hx.le (Nat.ne_zero_of_lt hq))]

end Ring

section GroupWithZero

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Distance from one of an `n`-th root.** If `c ≤ v n` and `v (x - 1) < c`, then a bound
`v (x ^ n - 1) ≤ c * γ` for the distance of `x ^ n` from one gives the bound `v (x - 1) ≤ γ`. -/
theorem map_sub_one_le_of_map_pow_sub_one_le (v : Valuation R Γ₀) {x : R} {n : ℕ} {c γ : Γ₀}
    (hc : c ≤ v (n : R)) (hx : v (x - 1) < c) (h : v (x ^ n - 1) ≤ c * γ) : v (x - 1) ≤ γ := by
  have hpow := v.map_one_add_pow_sub_one_of_lt (hx.trans_le hc)
  rw [add_sub_cancel] at hpow
  rw [hpow] at h
  exact le_of_mul_le_mul_left ((mul_le_mul_left hc _).trans h) (zero_le.trans_lt hx)

end GroupWithZero

section CommRing

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀] {v : Valuation R Γ₀}
  {p : ℕ}

variable (v) in
/-- For a prime `p` and `v (y - 1) ≤ 1`, the binomial coefficients `p.choose i`, `0 < i < p`, are
multiples of `p`, so `y ^ p - 1` and `(y - 1) ^ p` differ by at most `v p * v (y - 1)`. -/
theorem map_pow_sub_one_sub_pow_le (hp : p.Prime) {y : R} (hy : v (y - 1) ≤ 1) :
    v (y ^ p - 1 - (y - 1) ^ p) ≤ v (p : R) * v (y - 1) := by
  have h := add_pow_prime_eq hp (1 : R) (y - 1)
  rw [add_sub_cancel] at h
  have hy' : y ^ p - 1 - (y - 1) ^ p = p * (y - 1) *
      ∑ k ∈ Finset.Ioo 0 p, 1 ^ (k - 1) * (y - 1) ^ (p - k - 1) * ((p.choose k / p : ℕ) : R) := by
    rw [h]
    ring
  rw [hy', map_mul, map_mul]
  refine mul_le_of_le_one_right' (v.map_sum_le fun k _ ↦ ?_)
  rw [one_pow, one_mul, map_mul, map_pow]
  exact mul_le_one (pow_le_one hy _) (v.map_natCast_le_one _)

variable (v) in
/-- For a prime `p`, the distance of `y ^ p` from one is at most the larger of `v p * v (y - 1)` and
`v (y - 1) ^ p`. -/
theorem map_pow_sub_one_le_max_of_prime (hp : p.Prime) (y : R) :
    v (y ^ p - 1) ≤ max (v (p : R) * v (y - 1)) (v (y - 1) ^ p) := by
  rcases le_total (v (y - 1)) 1 with hy | hy
  · rw [← sub_add_cancel (y ^ p - 1) ((y - 1) ^ p), ← map_pow v (y - 1)]
    exact (v.map_add _ _).trans (max_le_max_right _ (v.map_pow_sub_one_sub_pow_le hp hy))
  · have hy' : v y ≤ v (y - 1) := by
      simpa using v.map_add_le (le_refl (v (y - 1))) (v.map_one.trans_le hy)
    refine le_max_of_le_right (v.map_sub_le ?_ (v.map_one.trans_le (one_le_pow_of_one_le hy p)))
    rw [map_pow]
    exact pow_le_pow_left hy' p

/-- The contraction estimate for `x ↦ x ^ p / (-p) ^ w`: if `v y ^ p ≤ v p ^ w`, `v d ≤ D` and
`D ^ (p - 1) < v p ^ w` with `D ≠ 0` and `w < p`, then `v ((y + d) ^ p - y ^ p) < v p ^ w * D`.
For the additive valuation `v₀` with `v₀ p = 1`: if `v₀ y ≥ w / p` and
`v₀ d ≥ δ > w / (p - 1)`, then `v₀ ((y + d) ^ p - y ^ p) > w + δ`. -/
theorem map_add_pow_sub_pow_lt [hp : Fact p.Prime] (hp1 : v (p : R) < 1) {w : ℕ} (hw : w < p)
    {y d : R} {D : Γ₀} (hy : v y ^ p ≤ v (p : R) ^ w) (hd : v d ≤ D) (hD0 : D ≠ 0)
    (hD : D ^ (p - 1) < v (p : R) ^ w) :
    v ((y + d) ^ p - y ^ p) < v (p : R) ^ w * D := by
  have hp1' := hp.out.one_le
  have hDpos : 0 < D := pos_iff_ne_zero.2 hD0
  have hD1 : D ≤ 1 := by
    by_contra! h
    exact (one_le_pow₀ h.le).not_gt (hD.trans_le (pow_le_one₀ zero_le (v.map_natCast_le_one p)))
  -- Every cross term is bounded by `v p * M ^ (p - 1) * D`, where `M = max (v y) D`.
  set M := max (v y) D with hMdef
  have hM : M ^ p ≤ v (p : R) ^ w := by
    rw [hMdef, max_pow_of_nonneg zero_le zero_le]
    exact max_le hy ((pow_le_pow_right_of_le_one hD1 (Nat.sub_le p 1)).trans hD.le)
  have hcross : v (p : R) * M ^ (p - 1) < v (p : R) ^ w := by
    apply TauCeti.mul_lt_pow_of_pow_le hp1 hw (zero_le.trans_lt hD)
    rw [pow_right_comm]
    exact pow_le_pow_left₀ zero_le hM _
  rw [add_pow_prime_eq' hp.out, add_assoc, add_sub_cancel_left]
  refine v.map_add_lt ?_ ?_
  · calc v (d ^ p) ≤ D ^ p := by rw [map_pow]; gcongr; exact zero_le
      _ = D ^ (p - 1) * D := by rw [← pow_succ, Nat.sub_add_cancel hp1']
      _ < v (p : R) ^ w * D := by gcongr
  rw [map_mul]
  calc v (p : R) * v (∑ k ∈ Finset.Ioo 0 p, y ^ k * d ^ (p - k) * ((p.choose k / p : ℕ) : R))
      ≤ v (p : R) * (M ^ (p - 1) * D) := by
        gcongr
        refine v.map_sum_le fun k hk => ?_
        obtain ⟨-, hkp⟩ := Finset.mem_Ioo.1 hk
        rw [map_mul, map_mul, map_pow, map_pow]
        calc v y ^ k * v d ^ (p - k) * v ((p.choose k / p : ℕ) : R)
            ≤ M ^ k * D ^ (p - k) * 1 := by
              gcongr
              exacts [zero_le, le_max_left _ _, zero_le, v.map_natCast_le_one _]
          _ = M ^ k * D ^ (p - k - 1) * D := by
              rw [mul_one, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
          _ ≤ M ^ k * M ^ (p - k - 1) * D := by gcongr; exact le_max_right _ _
          _ = M ^ (p - 1) * D := by rw [← pow_add]; congr 2; omega
    _ = v (p : R) * M ^ (p - 1) * D := (mul_assoc _ _ _).symm
    _ < v (p : R) ^ w * D := by gcongr

end CommRing

section CommRingGroupWithZero

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ}

/-- **The distance from one of a `p`-th power, far from one.** For a prime `p`, if
`v p < v (y - 1) ^ (p - 1)`, then `v (y ^ p - 1) = v (y - 1) ^ p`. -/
theorem map_pow_sub_one_eq_pow_of_prime_of_lt (v : Valuation R Γ₀) (hp : p.Prime) {y : R}
    (h : v (p : R) < v (y - 1) ^ (p - 1)) : v (y ^ p - 1) = v (y - 1) ^ p := by
  rcases le_or_gt (v (y - 1)) 1 with hy | hy
  · have hy0 : v (y - 1) ≠ 0 := fun h0 ↦ by
      simp [h0, Nat.sub_ne_zero_of_lt hp.one_lt] at h
    rw [← map_pow]
    refine v.map_eq_of_sub_lt ((v.map_pow_sub_one_sub_pow_le hp hy).trans_lt ?_)
    rw [map_pow, ← pow_sub_one_mul hp.ne_zero]
    exact mul_lt_mul_of_pos_right h (pos_iff_ne_zero.2 hy0)
  · have hy' : v y = v (y - 1) := (v.map_eq_of_sub_lt (by simpa [v.map_sub_swap] using hy))
    rw [← hy', ← map_pow]
    refine (v.map_eq_of_sub_lt ?_)
    simpa [hy'] using one_lt_pow₀ hy hp.ne_zero

end CommRingGroupWithZero

section DivisionRing

variable {K Γ₀ : Type*} [DivisionRing K] [LinearOrderedCommMonoidWithZero Γ₀]

/-- Raising a principal unit to an integer power of valuation one preserves its distance
from one, including negative powers. -/
@[simp] theorem map_one_add_zpow_sub_one (v : Valuation K Γ₀) {x : K} (hx : v x < 1)
    (n : ℤ) (hn : v (n : K) = 1) : v ((1 + x) ^ n - 1) = v x := by
  have : Nontrivial Γ₀ := ⟨⟨v x, 1, hx.ne⟩⟩
  cases n with
  | ofNat n => simpa using v.map_one_add_pow_sub_one hx n (by simpa using hn)
  | negSucc n =>
    rw [Int.cast_negSucc, v.map_neg] at hn
    have ha : v ((1 + x) ^ (n + 1)) = 1 := by rw [map_pow, v.map_one_add_of_lt hx, one_pow]
    have ha0 : (1 + x) ^ (n + 1) ≠ 0 := fun h => by simp [h] at ha
    -- `a⁻¹ - 1 = (1 - a) * a⁻¹`, and `a⁻¹` has valuation one along with `a`.
    have hinv : v ((1 + x) ^ (n + 1))⁻¹ = 1 := by
      simpa [ha] using congr(v $(mul_inv_cancel₀ ha0))
    have heq : ((1 + x) ^ (n + 1))⁻¹ - 1 =
        (1 - (1 + x) ^ (n + 1)) * ((1 + x) ^ (n + 1))⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ ha0]
    rw [zpow_negSucc, heq, map_mul, hinv, mul_one, map_sub_swap,
      v.map_one_add_pow_sub_one hx (n + 1) hn]

end DivisionRing

section DivisionRingGroupWithZero

variable {K Γ₀ : Type*} [DivisionRing K] [LinearOrderedCommGroupWithZero Γ₀]

/-- Integer powers, including negative ones, do not increase the distance between two elements
of valuation one. -/
theorem map_zpow_sub_zpow_le (v : Valuation K Γ₀) {x y : K} (hx : v x = 1) (hy : v y = 1)
    (n : ℤ) : v (x ^ n - y ^ n) ≤ v (x - y) := by
  have hpow (m : ℕ) : v (x ^ m - y ^ m) ≤ v (x - y) := by
    simpa using v.map_pow_sub_pow_le hx.le hy.le m
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hpow m
  have hx0 : x ≠ 0 := v.ne_zero_iff.mp (by simp [hx])
  have hy0 : y ≠ 0 := v.ne_zero_iff.mp (by simp [hy])
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    inv_sub_inv' (pow_ne_zero m hx0) (pow_ne_zero m hy0)]
  simpa [hx, hy, v.map_sub_swap (y ^ m)] using hpow m

end DivisionRingGroupWithZero

section Field

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]

/-- Translating by an element of smaller valuation gives the exact valuation of the
difference of integer powers, when the exponent has valuation one. -/
@[simp] theorem map_add_zpow_sub_zpow (v : Valuation F Γ₀) {y c : F}
    (hc : v c < v y) (n : ℤ) (hn : v (n : F) = 1) :
    v ((y + c) ^ n - y ^ n) = v y ^ (n - 1) * v c := by
  have hyv : v y ≠ 0 := (zero_le.trans_lt hc).ne'
  have hy0 : y ≠ 0 := v.ne_zero_iff.mp hyv
  have hx : v (c / y) < 1 := by
    rw [v.map_div]
    exact (div_lt_one₀ (pos_iff_ne_zero.mpr hyv)).mpr hc
  have he : y + c = y * (1 + c / y) := by field_simp
  have heq : (y + c) ^ n - y ^ n = y ^ n * ((1 + c / y) ^ n - 1) := by
    rw [he, mul_zpow]
    ring
  rw [heq, v.map_mul, map_zpow₀, v.map_one_add_zpow_sub_one hx n hn, v.map_div,
    zpow_sub₀ hyv, zpow_one]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

end Field

end Valuation
