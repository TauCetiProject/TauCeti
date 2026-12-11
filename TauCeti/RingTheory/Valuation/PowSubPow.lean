/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.Valuation.Basic

/-!
# The valuation of a difference of powers

For a valuation `v` on a ring and elements `x`, `y` with `v x ≤ c` and `v y ≤ c`, the identity
`x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y`, which needs no
commutativity, and the ultrametric inequality give

`v (x ^ n - y ^ n) ≤ v (x - y) * c ^ (n - 1)`.

This estimate controls the nonlinear terms of a power series on sufficiently deep inputs; for
instance, it shows that the logarithm is an isometry on the deep units of a local field.

The exact formulas here say that the `n`-th power of a principal unit `1 + x` with
`v x < v n` has distance `v n * v x` from one, so that powers whose exponent has valuation one
preserve the distance of a principal unit from one (natural powers over any ring, integer powers
over any division ring). Conversely, the distance of `x ^ n` from one bounds that of `x` once `x`
is close enough to one. When only `v x ≤ v n` is known, the same computation bounds that distance
by `v n * v x`. The formulas also compute differences of integer powers in a field after
translation by an element of smaller valuation. These give the displacement orders of explicit
uniformizers in wildly ramified Artin--Schreier extensions.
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

/-- **A bound for the distance from one of a power of a principal unit.** If `v x ≤ v n`, raising
`1 + x` to the `n`-th power multiplies its distance from one by at most `v n`. This is the
non-strict companion of `Valuation.map_one_add_pow_sub_one_of_lt`. -/
theorem map_one_add_pow_sub_one_le_of_le (v : Valuation R Γ₀) {x : R} {n : ℕ}
    (hx : v x ≤ v (n : R)) : v ((1 + x) ^ n - 1) ≤ v (n : R) * v x := by
  have ha : v (1 + x) ≤ 1 :=
    (v.map_add _ _).trans (max_le v.map_one.le (hx.trans (v.map_natCast_le_one n)))
  -- `(1 + x) ^ i - 1 = (∑ j < i, (1 + x) ^ j) * x`, where each `(1 + x) ^ j` has valuation at most
  -- one, so the geometric sum is congruent to `n` modulo `x`.
  have hgeom (i : ℕ) : (1 + x) ^ i - 1 = (∑ j ∈ Finset.range i, (1 + x) ^ j) * x := by
    rw [← geom_sum_mul, add_sub_cancel_left]
  have hsum : v ((∑ i ∈ Finset.range n, (1 + x) ^ i) - (n : R)) ≤ v x := by
    have hcast : (∑ i ∈ Finset.range n, (1 + x) ^ i) - (n : R) =
        ∑ i ∈ Finset.range n, ((1 + x) ^ i - 1) := by
      simp [Finset.sum_sub_distrib]
    rw [hcast]
    refine v.map_sum_le fun i _ ↦ ?_
    rw [hgeom, map_mul]
    exact mul_le_of_le_one_left' (v.map_sum_le fun j _ ↦ by rw [map_pow]; exact pow_le_one' ha j)
  have hs : v (∑ i ∈ Finset.range n, (1 + x) ^ i) ≤ v (n : R) := by
    have h := v.map_add ((∑ i ∈ Finset.range n, (1 + x) ^ i) - (n : R)) (n : R)
    rw [sub_add_cancel] at h
    exact h.trans (max_le (hsum.trans hx) le_rfl)
  rw [hgeom, map_mul]
  gcongr

/-- Raising a principal unit to a natural power of valuation one preserves its distance
from one. -/
@[simp] theorem map_one_add_pow_sub_one (v : Valuation R Γ₀) {x : R} (hx : v x < 1)
    (n : ℕ) (hn : v (n : R) = 1) : v ((1 + x) ^ n - 1) = v x := by
  rw [v.map_one_add_pow_sub_one_of_lt (hx.trans_eq hn.symm), hn, one_mul]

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
