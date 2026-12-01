/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Valuation.Basic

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

end Valuation

end
