/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Int.GCD
import TauCeti.Algebra.Ring.GeomSum

/-!
# Elementary bounds for valuations

Elementary consequences of the ultrametric inequality `v (x + y) ≤ max (v x) (v y)`: it
persists after raising both sides to a power, every integer has value at most `1`, two coprime
natural numbers cannot both have value less than `1`, and
when `v x ≠ v y` the corresponding inequality for `x - y` is an equality,
`v (x - y) = max (v x) (v y)`. The closed ball `{x | v x ≤ γ}` is also recorded as the
underlying set of Mathlib's additive subgroup `Valuation.leAddSubgroup`, and two elements of an
additive subgroup have the same class modulo it exactly when their difference lies in the ball.

## Main results

* `Valuation.map_add_pow_le_max`: `v (x + y) ^ n ≤ max (v x ^ n) (v y ^ n)`.
* `Valuation.map_natCast_le_one`, `Valuation.map_intCast_le_one`: `v n ≤ 1` for every natural
  number and every integer `n`.
* `Valuation.map_natCast_eq_one_of_coprime`: if `v n < 1`, every natural number coprime to `n` has
  value `1`; hence `v n ≤ v ℓ` for every prime `ℓ`
  (`Valuation.map_natCast_le_map_natCast_of_prime`).
* `Valuation.charZero_of_map_natCast_lt_one`: a ring without zero divisors in which some nonzero
  natural cast has value less than `1` has characteristic zero.
* `Valuation.map_natCast_eq_pow_factorization`: if `p` is prime with `v p < 1`, a nonzero natural
  number `n` has value `v p ^ k`, where `p ^ k` is the exact power of `p` dividing `n`.
* `Valuation.map_sub_of_distinct_val`: when `v x ≠ v y`, `v (x - y) = max (v x) (v y)`.
* `Valuation.map_add_mul_eq_of_lt_of_one_le`: if `v b < v a` and `1 ≤ v q`, then
  `v (b + a * q) = v a * v q`.
* `Valuation.map_units_eq_one_of_one_le`: a valuation that is at least `1` on all units is `1` on
  all units.
* `Valuation.map_eq_of_sub_lt_max`, `Valuation.map_le_iff_of_sub_lt_max`: if
  `v (x - y) < max (v y) γ`, then `x` and `y` have the same value as soon as one of the values is at
  least `γ`, and they satisfy the same bounds `v _ ≤ d` for `γ ≤ d`.
* `Valuation.coe_leAddSubgroup`: the subgroup `v.leAddSubgroup γ` is the set `{x | v x ≤ γ}`.
* `Valuation.quotientMk_eq_iff_map_sub_le`, `Valuation.quotientMk_eq_zero_iff_map_le`: classes
  modulo `v.leAddSubgroup γ` in an additive subgroup `S` agree exactly when `v (a - b) ≤ γ`.
* `Valuation.map_mul_mul_inv_le`: if `v a ≤ v b`, then `v (a * c * b⁻¹) ≤ v c`.
* `Valuation.map_eq_one_of_pow_eq_one`: a root of unity of nonzero order has valuation `1`.
* `Valuation.map_sub_one_pow_le_of_pow_eq_one`: a `p ^ n`-th root of unity `ζ`, `p` prime, has
  `v (ζ - 1) ^ p ^ n ≤ v p`.

The elements `x` with `v (x - 1) < 1`, those congruent to `1` modulo the maximal ideal of the
valuation, have valuation `1` and are closed under products, inverses, quotients and powers. Two
roots of unity of order `m` with `v m = 1` are congruent modulo the maximal ideal only if they are
equal (in particular, one is congruent to `1` only if it is `1`):

* `Valuation.map_eq_one_of_sub_one_lt_one`: if `v (x - 1) < 1`, then `v x = 1`.
* `Valuation.map_mul_sub_one_lt_one`, `Valuation.map_inv_sub_one_lt_one`,
  `Valuation.map_div_sub_one_lt_one`, `Valuation.map_pow_sub_one_lt_one`: closure under products,
  inverses, quotients and powers.
* `Valuation.map_prod_sub_one_lt_one`: closure under finite products.
* `Valuation.map_prod_inv_one_sub_inv_pow_sub_one_lt_one`: if `v x > 1`, then the finite products of
  factors `(1 - x⁻ᵐ)⁻¹` with `m ≠ 0` are such elements.
* `Valuation.eq_one_of_pow_eq_one_of_sub_one_lt_one`: in a ring without zero divisors, if
  `z ^ m = 1`, `v m = 1` and `v (z - 1) < 1`, then `z = 1`.
* `Valuation.eq_of_pow_eq_one_of_sub_lt_one`: in a commutative ring without zero divisors, two
  `m`-th roots of unity with `v m = 1` and `v (x - y) < 1` are equal.
* `Valuation.IsNontrivial.exists_ne_zero_map_lt`: a nontrivial valuation takes nonzero values below
  `1` and below any given nonzero value.
* `Valuation.exists_monotone_mul`: for any `t : m → Rˣ` over a finite linear order `m`, there
  exists `d : m → Rˣ` such that both `i ↦ v (d i)` and `i ↦ v ((d * t) i)` are monotone.
* `Valuation.map_iterate_eq_of_forall_map_eq`: if a self-map `σ` preserves `v`, then
  `v (σ^[n] x) = v x`.
* `Valuation.map_prod_range_pow_apply`: for a valuation-preserving ring endomorphism `σ`, the
  product `∏ l < p, (σ ^ l) x` has valuation `v x ^ p`.
* `Valuation.IsEquiv.monotone_valuation_comp_map_iff`,
  `Valuation.IsEquiv.strictMono_valuation_comp_map_iff`: invariance of monotonicity and strict
  monotonicity of valuation sequences under equivalent valuations.

## Provenance

`Valuation.map_sub_one_pow_le_of_pow_eq_one` is adapted from the lemma of the same name in
`grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated there for valuations `ℂ → ℝ≥0`.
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

/-- Every integer has value at most `1`. -/
theorem map_intCast_le_one (n : ℤ) : v (n : R) ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [v.map_natCast_le_one]

/-- A natural number coprime to a natural number of value less than `1` has value `1`. -/
theorem map_natCast_eq_one_of_coprime {m n : ℕ} (h : m.Coprime n) (hn : v (n : R) < 1) :
    v (m : R) = 1 := by
  refine (v.map_natCast_le_one m).antisymm (not_lt.mp fun hm ↦ ?_)
  -- Bézout's identity `1 = m * a + n * b` in `ℤ`, read in `R`.
  have hbez : (1 : R) = m * (m.gcdA n : R) + n * (m.gcdB n : R) := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) (h ▸ Nat.gcd_eq_gcd_ab m n)
  have hlt : v ((m : R) * (m.gcdA n : R) + n * (m.gcdB n : R)) < 1 :=
    v.map_add_lt
      (by rw [map_mul]; exact (mul_le_of_le_one_right' (v.map_intCast_le_one _)).trans_lt hm)
      (by rw [map_mul]; exact (mul_le_of_le_one_right' (v.map_intCast_le_one _)).trans_lt hn)
  rw [← hbez, map_one] at hlt
  exact hlt.false

/-- A ring without zero divisors in which the cast of some natural number `n` is nonzero and has
value less than `1` has characteristic zero: in characteristic `q > 0`, `n` would be coprime to `q`,
whose cast has value `0`, so `n` would have value `1`. -/
theorem charZero_of_map_natCast_lt_one [NoZeroDivisors R] {n : ℕ} (hn : v (n : R) < 1)
    (h0 : (n : R) ≠ 0) : CharZero R := by
  have : Nontrivial R := nontrivial_of_ne _ _ h0
  obtain ⟨q, _⟩ := CharP.exists R
  rcases CharP.char_is_prime_or_zero R q with hq | rfl
  · have hnq : n.Coprime q :=
      (hq.coprime_iff_not_dvd.mpr ((CharP.cast_eq_zero_iff R q n).not.mp h0)).symm
    refine absurd (v.map_natCast_eq_one_of_coprime hnq ?_) hn.ne
    rw [CharP.cast_eq_zero, map_zero]
    exact zero_le.trans_lt hn
  · exact CharP.charP_to_charZero R

/-- If `p` is prime with `v p < 1`, a nonzero natural number `n` has value `v p ^ k`, where `p ^ k`
is the exact power of `p` dividing `n`: the cofactor is coprime to `p`, so it has value `1`. -/
theorem map_natCast_eq_pow_factorization {p n : ℕ} (hp : p.Prime) (hv : v (p : R) < 1)
    (hn : n ≠ 0) : v (n : R) = v (p : R) ^ n.factorization p := by
  have hn' : (n : R) = (p : R) ^ n.factorization p * ((n / p ^ n.factorization p : ℕ) : R) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [hn', map_mul, map_pow, v.map_natCast_eq_one_of_coprime
    (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn))) hv, mul_one]

/-- A natural number `n` of value less than `1` has value at most that of every prime `ℓ`:
either `ℓ ∣ n`, or `ℓ` is coprime to `n` and has value `1`. -/
theorem map_natCast_le_map_natCast_of_prime {ℓ n : ℕ} (hℓ : ℓ.Prime) (hn : v (n : R) < 1) :
    v (n : R) ≤ v (ℓ : R) := by
  by_cases hdvd : ℓ ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right' (v.map_natCast_le_one k)
  · rw [v.map_natCast_eq_one_of_coprime ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hdvd) hn]
    exact hn.le

/-- When `x` and `y` have distinct valuations, `v (x - y) = max (v x) (v y)`. -/
theorem map_sub_of_distinct_val {x y : R} (h : v x ≠ v y) : v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, v.map_add_of_distinct_val (by simpa [v.map_neg] using h), v.map_neg]

/-- If `b` has smaller value than `a` and `q` has value at least `1`, then `a * q` dominates
`b + a * q`. -/
theorem map_add_mul_eq_of_lt_of_one_le {a b q : R} (hlt : v b < v a) (hq : 1 ≤ v q) :
    v (b + a * q) = v a * v q := by
  have h : v b < v (a * q) := by
    rw [map_mul]
    exact hlt.trans_le (le_mul_of_one_le_right' hq)
  rw [v.map_add_eq_of_lt_right h, map_mul]

/-- A valuation that is at least `1` on all units is `1` on all units. -/
theorem map_units_eq_one_of_one_le (hv : ∀ u : Rˣ, 1 ≤ v u) (u : Rˣ) : v u = 1 :=
  eq_one_of_mul_le_one_left (hv u) (hv u⁻¹) (by rw [← map_mul, u.mul_inv, map_one])

/-- If `v (x - y) < max (v y) γ` and one of the values `v x`, `v y` is at least `γ`, then
`v x = v y`. -/
theorem map_eq_of_sub_lt_max {x y : R} {γ : Γ₀} (h : v (x - y) < max (v y) γ)
    (hγ : γ ≤ v x ∨ γ ≤ v y) : v x = v y := by
  refine v.map_eq_of_sub_lt (lt_of_not_ge fun hle ↦ ?_)
  have hsub : v (x - y) < γ := (lt_max_iff.mp h).resolve_left hle.not_gt
  have hy : v y < γ := hle.trans_lt hsub
  have hx : v x < γ := by simpa using v.map_add_lt hsub hy
  exact hγ.elim hx.not_ge hy.not_ge

/-- If `v (x - y) < max (v y) γ`, then `x` and `y` satisfy the same bounds `v _ ≤ d` for every
`d ≥ γ`. -/
theorem map_le_iff_of_sub_lt_max {x y : R} {γ d : Γ₀} (h : v (x - y) < max (v y) γ)
    (hd : γ ≤ d) : v x ≤ d ↔ v y ≤ d := by
  by_cases hγ : γ ≤ v x ∨ γ ≤ v y
  · rw [v.map_eq_of_sub_lt_max h hγ]
  · rw [not_or, not_le, not_le] at hγ
    exact iff_of_true (hγ.1.le.trans hd) (hγ.2.le.trans hd)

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

/-- A `p ^ n`-th root of unity `ζ`, for a prime `p`, satisfies `v (ζ - 1) ^ p ^ n ≤ v p`. In
particular, if `v p < 1` then `v (ζ - 1) < 1`, so `ζ` is congruent to `1` modulo the maximal
ideal of the valuation ring. -/
theorem map_sub_one_pow_le_of_pow_eq_one {p n : ℕ} (hp : p.Prime) {ζ : R} (hζ : ζ ^ p ^ n = 1) :
    v (ζ - 1) ^ p ^ n ≤ v p := by
  have hζ1 : v (ζ - 1) ≤ 1 := (v.map_sub ζ 1).trans
    (by rw [v.map_eq_one_of_pow_eq_one (pow_ne_zero n hp.ne_zero) hζ, v.map_one, max_self])
  -- the binomial theorem gives `ζ ^ p ^ n = 1 + (ζ - 1) ^ p ^ n + p * r` with `v r ≤ 1`
  have hbin := (Commute.one_left (ζ - 1)).add_pow_prime_pow_eq' hp n
  rw [add_sub_cancel, hζ, one_pow] at hbin
  set r := ∑ k ∈ Finset.Ioo 0 (p ^ n), 1 ^ k * (ζ - 1) ^ (p ^ n - k) * ((p ^ n).choose k / p : ℕ)
  have hr : v r ≤ 1 := v.map_sum_le fun k _ ↦ by
    rw [v.map_mul, v.map_mul, one_pow, v.map_one, one_mul, v.map_pow]
    exact mul_le_one (pow_le_one hζ1 _) (v.map_natCast_le_one _)
  have hsum : (ζ - 1) ^ p ^ n + p * r = 0 := by
    rw [← add_right_inj (1 : R), ← add_assoc, ← hbin, add_zero]
  rw [← v.map_pow, eq_neg_of_add_eq_zero_left hsum, v.map_neg, v.map_mul]
  exact mul_le_of_le_one_right' hr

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

/-- A finite product of elements congruent to `1`, modulo elements of value less than `1`, is
congruent to `1`. -/
theorem map_prod_sub_one_lt_one {ι : Type*} {s : Finset ι} {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ₀] [Nontrivial Γ₀] (v : Valuation R Γ₀) {f : ι → R}
    (hf : ∀ i ∈ s, v (f i - 1) < 1) : v (∏ i ∈ s, f i - 1) < 1 :=
  Finset.prod_induction f (fun x ↦ v (x - 1) < 1) (fun _ _ ↦ v.map_mul_sub_one_lt_one)
    (by simp) hf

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

/-- If a map `σ` preserves the valuation `v`, then so does every iterate of `σ`. -/
theorem map_iterate_eq_of_forall_map_eq {σ : R → R} (hv : ∀ x, v (σ x) = v x) (n : ℕ) (x : R) :
    v (σ^[n] x) = v x :=
  congrFun (Function.iterate_invariant (funext hv) n) x

/-- For a valuation-preserving ring endomorphism `σ : R →+* R` of a commutative ring, the
valuation of the `p`-fold norm product `∏ l < p, (σ ^ l) x` is `v x ^ p`. -/
theorem map_prod_range_pow_apply {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {σ : R →+* R}
    (hv : ∀ x : R, v (σ x) = v x) (p : ℕ) (x : R) :
    v (∏ l ∈ Finset.range p, (σ ^ l) x) = v x ^ p := by
  rw [map_prod,
    Finset.prod_congr rfl fun l _ ↦ by
      rw [RingHom.coe_pow, v.map_iterate_eq_of_forall_map_eq hv],
    Finset.prod_const, Finset.card_range]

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

/-- If `x` has value greater than `1`, then a finite product of factors `(1 - x⁻ᵐ)⁻¹` with `m ≠ 0`
is congruent to `1`, modulo elements of value less than `1`. -/
theorem map_prod_inv_one_sub_inv_pow_sub_one_lt_one {ι : Type*} {s : Finset ι} {K Γ₀ : Type*}
    [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {x : K} (hx : 1 < v x)
    {m : ι → ℕ} (hm : ∀ i ∈ s, m i ≠ 0) : v (∏ i ∈ s, (1 - (x ^ m i)⁻¹)⁻¹ - 1) < 1 := by
  refine v.map_prod_sub_one_lt_one fun i hi ↦ v.map_inv_sub_one_lt_one ?_
  rw [sub_sub_cancel_left, Valuation.map_neg, map_inv₀, map_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hx (hm i hi))

/-- Elements congruent to `1` modulo the maximal ideal of `v` are closed under quotients. -/
theorem map_div_sub_one_lt_one {x y : K} (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) :
    v (x / y - 1) < 1 := by
  rw [div_eq_mul_inv]
  exact v.map_mul_sub_one_lt_one hx (v.map_inv_sub_one_lt_one hy)

variable {v} in
/-- For a nontrivial valuation there are nonzero elements whose value is smaller than `1` and than
the value of a given nonzero element. -/
theorem IsNontrivial.exists_ne_zero_map_lt (hv : v.IsNontrivial) {c : K} (hc : c ≠ 0) :
    ∃ x ≠ 0, v x < v c ∧ v x < 1 := by
  obtain ⟨t, ht0, ht⟩ := v.isNontrivial_iff_exists_lt_one.mp hv
  rcases le_total (v c) 1 with h | h
  · have hlt : v (c * t) < v c := by
      rw [map_mul]
      exact mul_lt_of_lt_one_right (v.pos_iff.mpr hc) ht
    exact ⟨c * t, mul_ne_zero hc ht0, hlt, hlt.trans_le h⟩
  · exact ⟨t, ht0, ht.trans_le h, ht⟩

/-- For any `t : m → Rˣ` over a finite linear order `m`, there exists a dominant diagonal tuple
`d : m → Rˣ` (meaning `i ↦ v (d i : R)` is monotone) such that `d * t` is also dominant. -/
theorem exists_monotone_mul {R Γ₀ m : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) [Finite m] [LinearOrder m] (t : m → Rˣ) :
    ∃ d : m → Rˣ, (Monotone fun i ↦ v (d i : R)) ∧ (Monotone fun i ↦ v ((d * t) i : R)) := by
  classical
  have := Fintype.ofFinite m
  let S : Finset Rˣ :=
    insert 1 ((Finset.univ ×ˢ Finset.univ).image fun p : m × m ↦ t p.fst * (t p.snd)⁻¹)
  obtain ⟨u, -, hu⟩ := S.exists_max_image (fun x : Rˣ ↦ v (x : R)) ⟨1, by simp [S]⟩
  have hu1 : 1 ≤ v (u : R) := by simpa using hu 1 (by simp [S])
  have hu_ratio (i j : m) : v (t i : R) ≤ v (u : R) * v (t j : R) := by
    have hle := hu _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩))
    simpa [← map_mul, mul_assoc] using mul_le_mul' hle (le_rfl (a := v (t j : R)))
  let e : m ≃o Fin (Fintype.card m) := (Fintype.orderIsoFinOfCardEq m rfl).symm
  refine ⟨fun i ↦ u ^ (e i : ℕ), fun i j hij ↦ by
      simpa using pow_le_pow_right₀ hu1 (e.monotone hij), fun i j hij ↦ ?_⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hpow := pow_le_pow_right₀ hu1 (Nat.succ_le_of_lt (e.strictMono hlt))
    calc v ((u ^ (e i : ℕ) * t i : Rˣ) : R)
        = v (u : R) ^ (e i : ℕ) * v (t i : R) := by simp
      _ ≤ v (u : R) ^ (e i : ℕ) * (v (u : R) * v (t j : R)) := mul_le_mul' le_rfl (hu_ratio i j)
      _ = v (u : R) ^ ((e i : ℕ) + 1) * v (t j : R) := by rw [pow_succ, mul_assoc]
      _ ≤ v (u : R) ^ (e j : ℕ) * v (t j : R) := mul_le_mul' hpow le_rfl
      _ = v ((u ^ (e j : ℕ) * t j : Rˣ) : R) := by simp

end Valuation

namespace Valuation.IsEquiv

variable {R S Γ₀ Γ₀' m : Type*} [Ring R] [Ring S]
  [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ₀'] [Preorder m]
  {v : Valuation R Γ₀} {w : Valuation S Γ₀'} {ι : R →+* S}

/-- Under `ι : R →+* S` with `(w.comap ι).IsEquiv v`, `i ↦ w (ι (t i))` is monotone
iff `i ↦ v (t i)` is monotone. -/
theorem monotone_valuation_comp_map_iff (hι : (w.comap ι).IsEquiv v) {t : m → R} :
    (Monotone fun i ↦ w (ι (t i))) ↔ Monotone fun i ↦ v (t i) := by
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  simpa only [Valuation.comap_apply] using hι (t i) (t j)

/-- Under `ι : R →+* S` with `(w.comap ι).IsEquiv v`, `i ↦ w (ι (t i))` is strictly increasing
iff `i ↦ v (t i)` is strictly increasing. -/
theorem strictMono_valuation_comp_map_iff (hι : (w.comap ι).IsEquiv v) {t : m → R} :
    (StrictMono fun i ↦ w (ι (t i))) ↔ StrictMono fun i ↦ v (t i) := by
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  simpa only [Valuation.comap_apply] using hι.lt_iff_lt (x := t i) (y := t j)

end Valuation.IsEquiv

end
