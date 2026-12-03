/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Ring.GeomSum

/-!
# Elementary bounds for valuations

Three elementary consequences of the ultrametric inequality `v (x + y) ≤ max (v x) (v y)`: it
persists after raising both sides to a power, every natural number has value at most `1`, and
when `v x ≠ v y` the corresponding inequality for `x - y` is an equality,
`v (x - y) = max (v x) (v y)`. The closed ball `{x | v x ≤ γ}` is also recorded as the
underlying set of Mathlib's additive subgroup `Valuation.leAddSubgroup`, and two elements of an
additive subgroup have the same class modulo it exactly when their difference lies in the ball.

## Main results

* `Valuation.map_add_pow_le_max`: `v (x + y) ^ n ≤ max (v x ^ n) (v y ^ n)`.
* `Valuation.map_natCast_le_one`: `v n ≤ 1` for every natural number `n`.
* `Valuation.map_sub_of_distinct_val`: when `v x ≠ v y`, `v (x - y) = max (v x) (v y)`.
* `Valuation.coe_leAddSubgroup`: the subgroup `v.leAddSubgroup γ` is the set `{x | v x ≤ γ}`.
* `Valuation.quotientMk_eq_iff_map_sub_le`, `Valuation.quotientMk_eq_zero_iff_map_le`: classes
  modulo `v.leAddSubgroup γ` in an additive subgroup `S` agree exactly when `v (a - b) ≤ γ`.
* `Valuation.map_mul_mul_inv_le`: if `v a ≤ v b`, then `v (a * c * b⁻¹) ≤ v c`.
* `Valuation.map_eq_one_of_pow_eq_one`: a root of unity of nonzero order has valuation `1`.

The elements `x` with `v (x - 1) < 1`, those congruent to `1` modulo the maximal ideal of the
valuation, have valuation `1` and are closed under products, inverses, quotients and powers. Two
roots of unity of order `m` with `v m = 1` are congruent modulo the maximal ideal only if they are
equal (in particular, one is congruent to `1` only if it is `1`):

* `Valuation.map_eq_one_of_sub_one_lt_one`: if `v (x - 1) < 1`, then `v x = 1`.
* `Valuation.map_mul_sub_one_lt_one`, `Valuation.map_inv_sub_one_lt_one`,
  `Valuation.map_div_sub_one_lt_one`, `Valuation.map_pow_sub_one_lt_one`: closure under products,
  inverses, quotients and powers.
* `Valuation.eq_one_of_pow_eq_one_of_sub_one_lt_one`: in a ring without zero divisors, if
  `z ^ m = 1`, `v m = 1` and `v (z - 1) < 1`, then `z = 1`.
* `Valuation.eq_of_pow_eq_one_of_sub_lt_one`: in a commutative ring without zero divisors, two
  `m`-th roots of unity with `v m = 1` and `v (x - y) < 1` are equal.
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

/-- Two elements of an additive subgroup `S` have the same class modulo the closed ball
`{x | v x ≤ γ}`, restricted to `S`, exactly when `v (a - b) ≤ γ`. -/
theorem quotientMk_eq_iff_map_sub_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation R Γ₀} {γ : Γ₀} {S : AddSubgroup R} (a b : S) :
    (QuotientAddGroup.mk a : S ⧸ (v.leAddSubgroup γ).addSubgroupOf S) = QuotientAddGroup.mk b ↔
      v ((a : R) - b) ≤ γ := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, mem_leAddSubgroup_iff]
  simp [Valuation.map_sub_swap, neg_add_eq_sub]

/-- An element of an additive subgroup `S` has the zero class modulo the closed ball
`{x | v x ≤ γ}`, restricted to `S`, exactly when `v a ≤ γ`. -/
theorem quotientMk_eq_zero_iff_map_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation R Γ₀} {γ : Γ₀} {S : AddSubgroup R} (a : S) :
    (QuotientAddGroup.mk a : S ⧸ (v.leAddSubgroup γ).addSubgroupOf S) = 0 ↔ v (a : R) ≤ γ := by
  simpa using quotientMk_eq_iff_map_sub_le a 0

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
theorem map_eq_one_of_sub_one_lt_one {x : R} (hx : v (x - 1) < 1) : v x = 1 := by
  simpa only [add_sub_cancel] using v.map_one_add_of_lt hx

/-- Elements congruent to `1` modulo the maximal ideal of `v` are closed under products. -/
theorem map_mul_sub_one_lt_one {x y : R} (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) :
    v (x * y - 1) < 1 := by
  have h : x * y - 1 = x * (y - 1) + (x - 1) := by rw [mul_sub, mul_one, sub_add_sub_cancel]
  have hx1 : v x = 1 := v.map_eq_one_of_sub_one_lt_one hx
  rw [h]
  refine v.map_add_lt ?_ hx
  rwa [map_mul, hx1, one_mul]

/-- Elements congruent to `1` modulo the maximal ideal of `v` are closed under powers. -/
theorem map_pow_sub_one_lt_one {x : R} (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  induction n with
  | zero => simpa using zero_le.trans_lt hx
  | succ n ih => rw [pow_succ]; exact v.map_mul_sub_one_lt_one ih hx

/-- **A root of unity congruent to `1` is `1` when its order is a unit for `v`.** In a ring
without zero divisors, if `z ^ m = 1` and `v m = 1`, then `v (z - 1) < 1` forces `z = 1`: otherwise
`1 + z + ⋯ + z ^ (m - 1) = 0`, while every term is congruent to `1`, so `m` would be congruent
to `0`. -/
theorem eq_one_of_pow_eq_one_of_sub_one_lt_one [NoZeroDivisors R] {z : R} {m : ℕ}
    (hz : z ^ m = 1) (hm : v m = 1) (h : v (z - 1) < 1) : z = 1 := by
  by_contra hz1
  have hsum : ∑ k ∈ Finset.range m, z ^ k = 0 :=
    (TauCeti.geom_sum_eq_zero_iff_pow_eq_one hz1 m).2 hz
  have hlt : v (∑ k ∈ Finset.range m, (z ^ k - 1)) < 1 :=
    v.map_sum_lt (zero_le.trans_lt h).ne' fun k _ ↦ v.map_pow_sub_one_lt_one h k
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_one, zero_sub,
    map_neg, hm] at hlt
  exact hlt.false

/-- **Two roots of unity congruent modulo the maximal ideal are equal when their order is a unit
for `v`.** In a commutative ring without zero divisors, if `x ^ m = 1`, `y ^ m = 1`, `v m = 1`,
and `v (x - y) < 1`, then `x = y`. -/
theorem eq_of_pow_eq_one_of_sub_lt_one {R : Type*} [CommRing R] [NoZeroDivisors R]
    (v : Valuation R Γ₀) {x y : R} {m : ℕ} (hx : x ^ m = 1) (hy : y ^ m = 1) (hm : v m = 1)
    (h : v (x - y) < 1) : x = y := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, map_zero] at hm
    exact (zero_le.trans_lt h).ne hm
  have hyy' : y * y ^ (m - 1) = 1 := by rw [mul_pow_sub_one hm0, hy]
  have hxy' : (x * y ^ (m - 1)) ^ m = 1 := by
    rw [mul_pow, hx, one_mul, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
  have hlt : v (x * y ^ (m - 1) - 1) < 1 := by
    rw [← hyy', ← sub_mul, map_mul, map_pow, v.map_eq_one_of_pow_eq_one hm0 hy, one_pow, mul_one]
    exact h
  have h1 : x * y ^ (m - 1) = 1 := v.eq_one_of_pow_eq_one_of_sub_one_lt_one hxy' hm hlt
  calc
    x = x * (y ^ (m - 1) * y) := by rw [pow_sub_one_mul hm0, hy, mul_one]
    _ = (x * y ^ (m - 1)) * y := (mul_assoc _ _ _).symm
    _ = y := by rw [h1, one_mul]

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
