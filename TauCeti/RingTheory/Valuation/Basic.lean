/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.CharP.Lemmas

/-!
# Elementary bounds for valuations

Three elementary consequences of the ultrametric inequality `v (x + y) ≤ max (v x) (v y)`: it
persists after raising both sides to a power, every natural number has value at most `1`, and
when `v x ≠ v y` the corresponding inequality for `x - y` is an equality,
`v (x - y) = max (v x) (v y)`. The closed ball `{x | v x ≤ γ}` is also recorded as the
underlying set of Mathlib's additive subgroup `Valuation.leAddSubgroup`.

## Main results

* `Valuation.map_add_pow_le_max`: `v (x + y) ^ n ≤ max (v x ^ n) (v y ^ n)`.
* `Valuation.map_natCast_le_one`: `v n ≤ 1` for every natural number `n`.
* `Valuation.map_sub_of_distinct_val`: when `v x ≠ v y`, `v (x - y) = max (v x) (v y)`.
* `Valuation.coe_leAddSubgroup`: the subgroup `v.leAddSubgroup γ` is the set `{x | v x ≤ γ}`.
* `Valuation.map_mul_mul_inv_le`: if `v a ≤ v b`, then `v (a * c * b⁻¹) ≤ v c`.
* `Valuation.map_eq_one_of_pow_eq_one`: a root of unity of nonzero order has valuation `1`.

The elements `x` with `v (x - 1) < 1`, those congruent to `1` modulo the maximal ideal of the
valuation, have valuation `1`, are closed under products, inverses, quotients and powers, and
contain every root of unity of prime order `ℓ` when `v ℓ < 1`:

* `Valuation.map_eq_one_of_sub_one_lt_one`: `v x = 1` when `v (x - 1) < 1`.
* `Valuation.map_mul_sub_one_lt_one`, `Valuation.map_inv_sub_one_lt_one`,
  `Valuation.map_div_sub_one_lt_one`, `Valuation.map_pow_sub_one_lt_one`: closure under products,
  inverses, quotients and powers.
* `Valuation.map_sub_one_lt_one_of_pow_eq_one`: if `ℓ` is prime, `v ℓ < 1` and `z ^ ℓ = 1`,
  then `v (z - 1) < 1`.
-/

public section

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

/-- The ultrametric inequality raised to a power: `v (x + y) ^ n ≤ max (v x ^ n) (v y ^ n)`. -/
theorem map_add_pow_le_max (x y : R) (n : ℕ) : v (x + y) ^ n ≤ max (v x ^ n) (v y ^ n) :=
  (pow_le_pow_left₀ zero_le (v.map_add x y) n).trans_eq (max_pow_of_nonneg zero_le zero_le n)

/-- Every natural number has value at most `1`. -/
theorem map_natCast_le_one (n : ℕ) : v (n : R) ≤ 1 := by
  simpa using v.map_sum_le (s := Finset.range n) (f := fun _ ↦ 1) fun _ _ ↦ v.map_one.le

/-- When `x` and `y` have distinct valuations, `v (x - y) = max (v x) (v y)`. -/
theorem map_sub_of_distinct_val {x y : R} (h : v x ≠ v y) : v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, v.map_add_of_distinct_val (by simpa [v.map_neg] using h), v.map_neg]

/-- The additive subgroup `v.leAddSubgroup γ` is the closed ball `{x | v x ≤ γ}`. -/
@[simp]
theorem coe_leAddSubgroup {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)
    (γ : Γ₀) : (v.leAddSubgroup γ : Set R) = {x | v x ≤ γ} :=
  Set.ext fun _ ↦ mem_leAddSubgroup_iff

/-- If `v a ≤ v b` in a division ring, then `v (a * c * b⁻¹) ≤ v c`. -/
theorem map_mul_mul_inv_le {K Γ₀ : Type*} [DivisionRing K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {a b c : K} (hab : v a ≤ v b) :
    v (a * c * b⁻¹) ≤ v c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [map_mul, map_mul, map_inv₀, mul_right_comm]
    have hpos : 0 < v b := pos_iff_ne_zero.mpr (by simp [hb])
    have hratio : v a * (v b)⁻¹ ≤ 1 := (mul_inv_le_iff₀ hpos).mpr (by simpa using hab)
    simpa using mul_le_mul_of_nonneg_right hratio zero_le

/-- A root of unity of nonzero order has valuation `1`. -/
theorem map_eq_one_of_pow_eq_one {z : R} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1) : v z = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le hn).mp (by rw [← map_pow, hz, map_one])

/-- An element congruent to `1` modulo the maximal ideal of `v` has valuation `1`. -/
theorem map_eq_one_of_sub_one_lt_one {x : R} (hx : v (x - 1) < 1) : v x = 1 :=
  v.map_one ▸ v.map_eq_of_sub_lt (by rwa [v.map_one])

/-- Elements congruent to `1` modulo the maximal ideal of `v` are closed under products. -/
theorem map_mul_sub_one_lt_one {x y : R} (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) :
    v (x * y - 1) < 1 := by
  have h : x * y - 1 = x * (y - 1) + (x - 1) := by rw [mul_sub, mul_one, sub_add_sub_cancel]
  rw [h]
  refine v.map_add_lt ?_ hx
  rwa [map_mul, v.map_eq_one_of_sub_one_lt_one hx, one_mul]

/-- Elements congruent to `1` modulo the maximal ideal of `v` are closed under powers. -/
theorem map_pow_sub_one_lt_one {x : R} (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  induction n with
  | zero => simpa using zero_le.trans_lt hx
  | succ n ih => rw [pow_succ]; exact v.map_mul_sub_one_lt_one ih hx

/-- A root of unity `z` of prime order `ℓ` is congruent to `1` modulo the maximal ideal of `v`
when `v ℓ < 1`, since `(z - 1) ^ ℓ` is `ℓ` times an element of valuation at most `1`. -/
theorem map_sub_one_lt_one_of_pow_eq_one {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hvℓ : v ℓ < 1) {z : R} (hz : z ^ ℓ = 1) : v (z - 1) < 1 := by
  have hz1 : v z = 1 := v.map_eq_one_of_pow_eq_one hℓ.ne_zero hz
  set S := ∑ k ∈ Finset.Ioo 0 ℓ, z ^ (k - 1) * (-1) ^ (ℓ - k - 1) * ((ℓ.choose k / ℓ : ℕ) : R)
  have hS : v S ≤ 1 := v.map_sum_le fun k _ ↦ by
    rw [map_mul, map_mul, map_pow, map_pow, hz1, map_neg, map_one, one_pow, one_pow, one_mul,
      one_mul]
    exact v.map_natCast_le_one _
  have hr : (z - 1) ^ ℓ = (1 + (-1) ^ ℓ) - ℓ * (z * S) := by
    rw [sub_eq_add_neg z, add_pow_prime_eq hℓ, hz]
    ring
  -- `1 + (-1) ^ ℓ` is `ℓ` for `ℓ = 2` and `0` for odd `ℓ`, so `(z - 1) ^ ℓ = ℓ * w`, `v w ≤ 1`.
  have hzS : v (z * S) ≤ 1 := by rw [map_mul, hz1, one_mul]; exact hS
  obtain ⟨w, hw, hwz⟩ : ∃ w, v w ≤ 1 ∧ (z - 1) ^ ℓ = ℓ * w := by
    rcases hℓ.eq_two_or_odd' with rfl | hodd
    · refine ⟨1 - z * S, (v.map_sub _ _).trans (max_le v.map_one.le hzS), ?_⟩
      rw [hr]
      push_cast
      ring
    · refine ⟨-(z * S), (v.map_neg _).le.trans hzS, ?_⟩
      rw [hr, hodd.neg_one_pow]
      ring
  have hlt : v (z - 1) ^ ℓ < 1 := by
    rw [← map_pow, hwz, map_mul]
    exact (mul_le_of_le_one_right' hw).trans_lt hvℓ
  by_contra! h
  exact hlt.not_ge (one_le_pow_of_one_le' h ℓ)

end Valuation

namespace Valuation

variable {K Γ₀ : Type*} [DivisionRing K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- Elements congruent to `1` modulo the maximal ideal of `v` are closed under inverses. -/
theorem map_inv_sub_one_lt_one {x : K} (hx : v (x - 1) < 1) : v (x⁻¹ - 1) < 1 := by
  have hx1 : v x = 1 := v.map_eq_one_of_sub_one_lt_one hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
  have h : x⁻¹ - 1 = -(x⁻¹ * (x - 1)) := by
    rw [mul_sub, inv_mul_cancel₀ hx0, mul_one, neg_sub]
  rwa [h, map_neg, map_mul, map_inv₀, hx1, inv_one, one_mul]

/-- Elements congruent to `1` modulo the maximal ideal of `v` are closed under quotients. -/
theorem map_div_sub_one_lt_one {x y : K} (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) :
    v (x / y - 1) < 1 := by
  rw [div_eq_mul_inv]
  exact v.map_mul_sub_one_lt_one hx (v.map_inv_sub_one_lt_one hy)

end Valuation

end
