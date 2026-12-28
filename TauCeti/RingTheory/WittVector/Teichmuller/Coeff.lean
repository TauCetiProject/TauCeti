/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.TeichmullerSeries

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.WittVector.Teichmuller.Basic

/-!
# Teichmüller coordinates of Witt vectors over a perfect ring

Let `R` be a perfect ring of characteristic `p`. Every Witt vector `x : 𝕎 R` is the `p`-adic sum
`x = ∑ₙ [xₙ] pⁿ` of Teichmüller representatives, where `xₙ` is the `p ^ n`-th root of the `n`-th
Witt coordinate of `x` (`WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff`). This file
names `xₙ` the `n`-th *Teichmüller coordinate* `x.teichmullerCoeff n` and records how it behaves:
it is determined by `x` modulo `p ^ (n + 1)`, it reads off the coefficients of a finite
Teichmüller sum, and multiplication by `[c]` multiplies every Teichmüller coordinate by `c`, while
multiplication by `p` shifts them. The coordinates determine `x`, so divisibility by `[c]` and
regularity of `[c]` can be read off coordinatewise. These coordinates are the input to the Gauss
valuations on `A_inf = W(𝒪_F)`.

## Main definitions

* `WittVector.teichmullerCoeff` : the Teichmüller coordinates of a Witt vector.

## Main results

* `WittVector.pow_dvd_sub_sum_teichmullerCoeff` : the Teichmüller expansion modulo `p ^ (n + 1)`.
* `WittVector.exists_eq_sum_teichmullerCoeff_add_pow_mul` : the splitting
  `x = ∑_{i < m} [xᵢ] pⁱ + pᵐ b` of the Teichmüller expansion.
* `WittVector.exists_eq_teichmuller_add_natCast_mul` : the splitting `x = [x₀] + p s`, where `s`
  has Teichmüller coordinates `sₙ = xₙ₊₁`.
* `WittVector.teichmullerCoeff_sum_teichmuller_mul_pow` : the Teichmüller coordinates of a finite
  Teichmüller sum `∑_{j ∈ s} [aⱼ] pʲ` are the `aᵢ` for `i ∈ s`, and vanish off `s`.
* `WittVector.pow_dvd_sub_iff_forall_teichmullerCoeff_eq` : two Witt vectors are congruent
  modulo `p ^ (n + 1)` exactly when their first `n + 1` Teichmüller coordinates agree.
* `WittVector.map_teichmullerCoeff` : Teichmüller coordinates are natural in the ring.
* `WittVector.p_pow_two_dvd_teichmuller_sub_teichmuller_add_iff`,
  `WittVector.p_pow_two_dvd_teichmuller_mul_sub_teichmuller_mul_add_iff` : divisibility by `p ^ 2`
  of `[a] - [b] + p x` and of `[a] x - [b] y + p z`, in Teichmüller coordinates.
* `WittVector.teichmullerCoeff_teichmuller_mul` : `[c] x` has Teichmüller coordinates `c xₙ`.
* `WittVector.add_teichmullerCoeff_one`, `WittVector.mul_teichmullerCoeff_one` : the coordinates in
  position `1` of a sum and of a product.
* `WittVector.teichmullerCoeff_injective` : a Witt vector is determined by its Teichmüller
  coordinates.
* `WittVector.teichmullerCoeff_mul_natCast_pow_add` : `x pᵐ` has Teichmüller coordinates `xₙ` in
  position `n + m`, and `0` below `m` (`WittVector.teichmullerCoeff_mul_natCast_pow_of_lt`).
* `WittVector.teichmuller_dvd_iff` : `[c]` divides `x` iff `c` divides every `xₙ`; hence `[c]`
  divides `x pᵐ` only if it divides `x` (`WittVector.teichmuller_dvd_mul_natCast_pow_iff`).
* `WittVector.teichmuller_mem_nonZeroDivisors_iff` : `[c]` is a nonzerodivisor iff `c` is.
* `WittVector.p_mem_nonZeroDivisors`, `WittVector.isRegular_natCast` : `p` is a nonzerodivisor.
* `WittVector.teichmuller_add_sub_teichmuller_mem_span_p` : `[a] + [b] - [a + b] ∈ (p)`.
* `WittVector.ringHom_ext_teichmuller` : a ring homomorphism from `𝕎 R` to a `p`-adically
  separated ring is determined by its values on Teichmüller representatives.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapter 1.
-/

public section

namespace WittVector

open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

local notation "𝕎" => WittVector p

variable (p) in
omit [CharP R p] [PerfectRing R p] in
/-- The Teichmüller representative `[a]` of `a ≠ 0` is nonzero, as its `0`-th coordinate is `a`. -/
theorem teichmuller_ne_zero {a : R} (ha : a ≠ 0) : teichmuller p a ≠ 0 := fun h ↦
  ha (by simpa using congrArg (coeff · 0) h)

/-- Teichmüller representatives are additive modulo `p`: `[a] + [b] - [a + b] ∈ (p)`. -/
theorem teichmuller_add_sub_teichmuller_mem_span_p (a b : R) :
    teichmuller p a + teichmuller p b - teichmuller p (a + b) ∈ Ideal.span {(p : 𝕎 R)} := by
  rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, map_add,
    constantCoeff_apply, constantCoeff_apply, constantCoeff_apply,
    teichmuller_coeff_zero, teichmuller_coeff_zero, teichmuller_coeff_zero, sub_self]

/-- The `n`-th **Teichmüller coordinate** of a Witt vector `x` over a perfect ring of
characteristic `p`: the `p ^ n`-th root of the `n`-th Witt coordinate of `x`. These are the
coefficients of the Teichmüller expansion `x = ∑ₙ [xₙ] pⁿ`. -/
noncomputable def teichmullerCoeff (x : 𝕎 R) (n : ℕ) : R :=
  (iterateFrobeniusEquiv R p n).symm (x.coeff n)

/-- The `n`-th Teichmüller coordinate is a `p ^ n`-th root of the `n`-th Witt coordinate. -/
@[simp]
theorem teichmullerCoeff_pow (x : 𝕎 R) (n : ℕ) : x.teichmullerCoeff n ^ p ^ n = x.coeff n :=
  (iterateFrobeniusEquiv R p n).apply_symm_apply _

/-- The Teichmüller coordinate is characterised by its `p ^ n`-th power. -/
theorem teichmullerCoeff_eq_iff {x : 𝕎 R} {n : ℕ} {a : R} :
    x.teichmullerCoeff n = a ↔ x.coeff n = a ^ p ^ n := by
  rw [teichmullerCoeff, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def]

/-- The `0`-th Teichmüller coordinate is the `0`-th Witt coordinate. -/
@[simp]
theorem teichmullerCoeff_zero (x : 𝕎 R) : x.teichmullerCoeff 0 = x.coeff 0 := by
  simp [teichmullerCoeff_eq_iff]

/-- The Teichmüller coordinates of `0` vanish. -/
@[simp]
theorem zero_teichmullerCoeff (n : ℕ) : (0 : 𝕎 R).teichmullerCoeff n = 0 := by
  simp [teichmullerCoeff]

/-- Teichmüller coordinates are natural in the perfect ring. -/
@[simp]
theorem map_teichmullerCoeff {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (f : R →+* S)
    (x : 𝕎 R) (n : ℕ) : (map f x).teichmullerCoeff n = f (x.teichmullerCoeff n) := by
  rw [teichmullerCoeff_eq_iff, map_coeff, ← map_pow, teichmullerCoeff_pow]

/-- The Teichmüller coordinates of a finite Teichmüller sum `∑_{j ∈ s} [aⱼ] pʲ` are the `aᵢ` for
`i ∈ s`, and vanish off `s`. -/
@[simp]
theorem teichmullerCoeff_sum_teichmuller_mul_pow (a : ℕ → R) (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, teichmuller p (a j) * (p : 𝕎 R) ^ j).teichmullerCoeff i =
      if i ∈ s then a i else 0 := by
  have hcoeff (j k : ℕ) : (teichmuller p (a j) * (p : 𝕎 R) ^ j).coeff k =
      if k = j then a j ^ p ^ j else 0 := by
    split_ifs with h
    · rw [h, teichmuller_mul_pow_coeff]
    · exact teichmuller_mul_pow_coeff_of_ne _ h
  rw [teichmullerCoeff_eq_iff, sum_coeff_eq_coeff_sum]
  · simp only [hcoeff, Finset.sum_ite_eq]
    split_ifs <;> simp [hp.out.ne_zero]
  · refine fun k ↦ ⟨fun ⟨j, _, hj⟩ ⟨l, _, hl⟩ ↦ Subtype.ext ?_⟩
    simp only [hcoeff, ne_eq, ite_eq_right_iff, not_forall] at hj hl
    exact hj.1.symm.trans hl.1

/-- The Teichmüller coordinates of `p ^ m`: `1` in position `m` and `0` elsewhere. -/
@[simp]
theorem teichmullerCoeff_natCast_pow (m n : ℕ) :
    ((p : 𝕎 R) ^ m).teichmullerCoeff n = if n = m then 1 else 0 := by
  simpa using teichmullerCoeff_sum_teichmuller_mul_pow (p := p) (fun _ ↦ (1 : R)) {m} n

/-- The Teichmüller coordinates of `[a]`: `a` in position `0` and `0` elsewhere. -/
@[simp]
theorem teichmullerCoeff_teichmuller (a : R) (n : ℕ) :
    (teichmuller p a).teichmullerCoeff n = if n = 0 then a else 0 := by
  simpa using teichmullerCoeff_sum_teichmuller_mul_pow (p := p) (fun _ ↦ a) {0} n

/-- **The Teichmüller expansion**: `x` is congruent to `∑_{i ≤ n} [xᵢ] pⁱ` modulo `p ^ (n + 1)`. -/
theorem pow_dvd_sub_sum_teichmullerCoeff (x : 𝕎 R) (n : ℕ) :
    (p : 𝕎 R) ^ (n + 1) ∣ x - ∑ i ≤ n, teichmuller p (x.teichmullerCoeff i) * (p : 𝕎 R) ^ i := by
  simpa [teichmullerCoeff, iterateFrobeniusEquiv_symm] using
    dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n

/-- Splitting the Teichmüller expansion of `x` after `m` terms: `x = ∑_{i < m} [xᵢ] pⁱ + pᵐ b`. -/
theorem exists_eq_sum_teichmullerCoeff_add_pow_mul (x : 𝕎 R) (m : ℕ) :
    ∃ b : 𝕎 R, x = ∑ i ∈ Finset.range m, teichmuller p (x.teichmullerCoeff i) * (p : 𝕎 R) ^ i +
      (p : 𝕎 R) ^ m * b := by
  cases m with
  | zero => exact ⟨x, by simp⟩
  | succ n =>
    obtain ⟨b, hb⟩ := pow_dvd_sub_sum_teichmullerCoeff x n
    exact ⟨b, by rw [Nat.range_succ_eq_Iic, ← hb, add_sub_cancel]⟩

/-- Splitting off the zeroth Teichmüller coordinate: `x = [x₀] + p s`, where the Teichmüller
coordinates of `s` are those of `x` shifted down by one, `sₙ = xₙ₊₁`. -/
theorem exists_eq_teichmuller_add_natCast_mul (x : 𝕎 R) :
    ∃ s : 𝕎 R, x = teichmuller p (x.teichmullerCoeff 0) + p * s ∧
      ∀ n, s.teichmullerCoeff n = x.teichmullerCoeff (n + 1) := by
  obtain ⟨s, hs⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul x 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one] at hs
  refine ⟨s, hs, fun n ↦ ?_⟩
  -- the Witt coordinates of `[x₀]` and of `p s` have disjoint supports
  have hcoeff : x.coeff (n + 1) = s.coeff n ^ p := by
    rw [hs, coeff_add_of_disjoint, teichmuller_coeff_pos p _ _ n.succ_pos, zero_add, mul_comm,
      mul_charP_coeff_succ]
    rintro (_ | k)
    · exact .inr (by simpa [mul_comm] using mul_pow_charP_coeff_zero s (m := 0) (n := 1) one_pos)
    · exact .inl (teichmuller_coeff_pos p _ _ k.succ_pos)
  refine (teichmullerCoeff_eq_iff.mpr ?_).symm
  rw [hcoeff, ← teichmullerCoeff_pow, ← pow_mul, ← pow_succ]

/-- Two Witt vectors are congruent modulo `p ^ (n + 1)` exactly when their first `n + 1`
Teichmüller coordinates agree. -/
theorem pow_dvd_sub_iff_forall_teichmullerCoeff_eq {x y : 𝕎 R} {n : ℕ} :
    (p : 𝕎 R) ^ (n + 1) ∣ x - y ↔ ∀ i ≤ n, x.teichmullerCoeff i = y.teichmullerCoeff i := by
  rw [← Ideal.mem_span_singleton, mem_span_p_pow_iff_le_coeff_eq_zero,
    ← le_coeff_eq_iff_le_sub_coeff_eq_zero]
  simp only [Nat.lt_succ_iff, teichmullerCoeff, EquivLike.apply_eq_iff_eq]

/-- Multiplication by a Teichmüller representative `[c]` multiplies every Teichmüller coordinate
by `c`. -/
@[simp]
theorem teichmullerCoeff_teichmuller_mul (c : R) (x : 𝕎 R) (n : ℕ) :
    (teichmuller p c * x).teichmullerCoeff n = c * x.teichmullerCoeff n := by
  rw [teichmullerCoeff_eq_iff, teichmuller_mul_coeff, mul_pow, teichmullerCoeff_pow]

/-- A Witt vector over a perfect ring is determined by its Teichmüller coordinates. -/
theorem teichmullerCoeff_injective : Function.Injective (teichmullerCoeff : 𝕎 R → ℕ → R) :=
  fun x y h ↦ ext fun n ↦ by rw [← teichmullerCoeff_pow, ← teichmullerCoeff_pow, congrFun h n]

/-- Multiplication by `p ^ m` shifts the Teichmüller coordinates up by `m`. -/
@[simp]
theorem teichmullerCoeff_mul_natCast_pow_add (x : 𝕎 R) (m n : ℕ) :
    (x * (p : 𝕎 R) ^ m).teichmullerCoeff (n + m) = x.teichmullerCoeff n := by
  rw [teichmullerCoeff_eq_iff, mul_pow_charP_coeff_succ, ← teichmullerCoeff_pow, ← pow_mul,
    ← pow_add]

/-- The first `m` Teichmüller coordinates of `x * p ^ m` vanish. -/
theorem teichmullerCoeff_mul_natCast_pow_of_lt (x : 𝕎 R) {m n : ℕ} (h : n < m) :
    (x * (p : 𝕎 R) ^ m).teichmullerCoeff n = 0 := by
  rw [teichmullerCoeff_eq_iff, mul_pow_charP_coeff_zero _ h,
    zero_pow (pow_ne_zero n hp.out.ne_zero)]

/-- The Teichmüller representative `[c]` divides `x` exactly when `c` divides every Teichmüller
coordinate of `x`. -/
theorem teichmuller_dvd_iff {c : R} {x : 𝕎 R} :
    teichmuller p c ∣ x ↔ ∀ n, c ∣ x.teichmullerCoeff n := by
  refine ⟨fun ⟨y, hy⟩ n ↦ ⟨y.teichmullerCoeff n, by rw [hy, teichmullerCoeff_teichmuller_mul]⟩,
    fun h ↦ ?_⟩
  choose y hy using h
  have hmk (n : ℕ) : (mk p fun n ↦ y n ^ p ^ n).teichmullerCoeff n = y n :=
    teichmullerCoeff_eq_iff.mpr (congrFun (coeff_mk p _) n)
  exact ⟨_, teichmullerCoeff_injective <| funext fun n ↦ by
    rw [teichmullerCoeff_teichmuller_mul, hmk, hy]⟩

/-- Over a perfect ring, `[c]` divides `x * p ^ m` only if it divides `x`: the factor `p ^ m`
merely shifts the Teichmüller coordinates. -/
@[simp]
theorem teichmuller_dvd_mul_natCast_pow_iff {c : R} {x : 𝕎 R} {m : ℕ} :
    teichmuller p c ∣ x * (p : 𝕎 R) ^ m ↔ teichmuller p c ∣ x :=
  ⟨fun h ↦ teichmuller_dvd_iff.mpr fun n ↦ by
    simpa using teichmuller_dvd_iff.mp h (n + m), (Dvd.dvd.mul_right · _)⟩

/-- The Teichmüller representative `[c]` is a nonzerodivisor of `𝕎 R` exactly when `c` is a
nonzerodivisor of `R`. -/
@[simp]
theorem teichmuller_mem_nonZeroDivisors_iff {c : R} :
    teichmuller p c ∈ (𝕎 R)⁰ ↔ c ∈ R⁰ := by
  simp only [mem_nonZeroDivisors_iff_left]
  refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ teichmullerCoeff_injective <| funext fun n ↦ ?_⟩
  · simpa using congrArg (coeff · 0) (h (teichmuller p a) (by rw [← map_mul, ha, teichmuller_zero]))
  · rw [zero_teichmullerCoeff]
    exact h _ (by rw [← teichmullerCoeff_teichmuller_mul, hx, zero_teichmullerCoeff])

/-- Over a perfect ring of characteristic `p`, `p` is a nonzerodivisor of `𝕎 R`. -/
theorem p_mem_nonZeroDivisors : (p : 𝕎 R) ∈ (𝕎 R)⁰ :=
  mem_nonZeroDivisors_iff_right.mpr eq_zero_of_p_mul_eq_zero

/-- Over a perfect ring of characteristic `p`, `p` is regular in `𝕎 R`. -/
theorem isRegular_natCast : IsRegular (p : 𝕎 R) :=
  isRegular_iff_mem_nonZeroDivisors.mpr p_mem_nonZeroDivisors

/-- The Teichmüller coordinate in position `1` of `x + p y` is `x₁ + y₀`. -/
@[simp]
theorem add_natCast_mul_teichmullerCoeff_one (x y : 𝕎 R) :
    (x + (p : 𝕎 R) * y).teichmullerCoeff 1 = x.teichmullerCoeff 1 + y.coeff 0 := by
  obtain ⟨s, hs, hs'⟩ := exists_eq_teichmuller_add_natCast_mul x
  obtain ⟨t, ht, ht'⟩ := exists_eq_teichmuller_add_natCast_mul (x + (p : 𝕎 R) * y)
  have h₀ : (x + (p : 𝕎 R) * y).teichmullerCoeff 0 = x.teichmullerCoeff 0 := by
    simp only [teichmullerCoeff_zero, ← constantCoeff_apply, map_add, map_mul, map_natCast,
      CharP.cast_eq_zero, zero_mul, add_zero]
  have hst : (p : 𝕎 R) * t = p * (s + y) := by
    rw [h₀] at ht
    linear_combination hs - ht
  rw [← hs' 0, ← ht' 0, isRegular_natCast.left hst]
  simp only [teichmullerCoeff_zero, ← constantCoeff_apply, map_add]

/-- **The Teichmüller coordinate in position `1` of a sum.** It differs from the sum of the
coordinates by the coordinate of `[x₀] + [y₀]`, a function of the zeroth coordinates. -/
theorem add_teichmullerCoeff_one (x y : 𝕎 R) :
    (x + y).teichmullerCoeff 1 = x.teichmullerCoeff 1 + y.teichmullerCoeff 1 +
      (teichmuller p (x.coeff 0) + teichmuller p (y.coeff 0)).teichmullerCoeff 1 := by
  obtain ⟨s, hs, hs'⟩ := exists_eq_teichmuller_add_natCast_mul x
  obtain ⟨t, ht, ht'⟩ := exists_eq_teichmuller_add_natCast_mul y
  have h : x + y = teichmuller p (x.coeff 0) + teichmuller p (y.coeff 0) + p * (s + t) := by
    rw [← teichmullerCoeff_zero, ← teichmullerCoeff_zero]
    linear_combination hs + ht
  rw [h, add_natCast_mul_teichmullerCoeff_one, ← hs' 0, ← ht' 0]
  simp only [teichmullerCoeff_zero, ← constantCoeff_apply, map_add]
  ring

/-- **The Teichmüller coordinate in position `1` of a product** is `x₀ y₁ + x₁ y₀`. -/
theorem mul_teichmullerCoeff_one (x y : 𝕎 R) :
    (x * y).teichmullerCoeff 1 =
      x.coeff 0 * y.teichmullerCoeff 1 + x.teichmullerCoeff 1 * y.coeff 0 := by
  obtain ⟨s, hs, hs'⟩ := exists_eq_teichmuller_add_natCast_mul x
  have h : x * y = teichmuller p (x.coeff 0) * y + p * (s * y) := by
    rw [← teichmullerCoeff_zero]
    linear_combination y * hs
  rw [h, add_natCast_mul_teichmullerCoeff_one, teichmullerCoeff_teichmuller_mul, ← hs' 0,
    mul_coeff_zero, teichmullerCoeff_zero]

/-- **Two-term congruences modulo `p ^ 2`.** Over a perfect ring, `p ^ 2` divides
`[a] - [b] + p x` exactly when `a = b` and `x₀ = 0`. -/
theorem p_pow_two_dvd_teichmuller_sub_teichmuller_add_iff {a b : R} {x : 𝕎 R} :
    (p : 𝕎 R) ^ 2 ∣ teichmuller p a - teichmuller p b + p * x ↔ a = b ∧ x.coeff 0 = 0 := by
  have hx : (p : 𝕎 R) ^ 2 ∣ p * x ↔ x.coeff 0 = 0 := by
    rw [pow_two, dvd_cancel_left_mem_nonZeroDivisors p_mem_nonZeroDivisors,
      ← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain rfl : a = b := by
      have := (dvd_pow_self (p : 𝕎 R) two_ne_zero).trans h
      rw [dvd_add_left (dvd_mul_right _ _), ← pow_one (p : 𝕎 R), ← zero_add 1,
        pow_dvd_sub_iff_forall_teichmullerCoeff_eq] at this
      simpa using this 0 le_rfl
    exact ⟨rfl, hx.mp (by simpa using h)⟩
  · rintro ⟨rfl, h⟩
    simpa using hx.mpr h

/-- `p ^ 2` divides `[a] x - [b] y + p z` exactly when `a x₀ = b y₀` and
`a x₁ - b y₁ + z₀ = 0`, where `xₙ`, `yₙ`, `zₙ` are the Teichmüller coordinates. -/
theorem p_pow_two_dvd_teichmuller_mul_sub_teichmuller_mul_add_iff {a b : R} {x y z : 𝕎 R} :
    (p : 𝕎 R) ^ 2 ∣ teichmuller p a * x - teichmuller p b * y + p * z ↔
      a * x.teichmullerCoeff 0 = b * y.teichmullerCoeff 0 ∧
        a * x.teichmullerCoeff 1 - b * y.teichmullerCoeff 1 + z.teichmullerCoeff 0 = 0 := by
  obtain ⟨s, hs, hs'⟩ := exists_eq_teichmuller_add_natCast_mul x
  obtain ⟨t, ht, ht'⟩ := exists_eq_teichmuller_add_natCast_mul y
  have h : teichmuller p a * x - teichmuller p b * y + p * z =
      teichmuller p (a * x.teichmullerCoeff 0) - teichmuller p (b * y.teichmullerCoeff 0) +
        p * (teichmuller p a * s - teichmuller p b * t + z) := by
    rw [map_mul, map_mul]
    linear_combination teichmuller p a * hs - teichmuller p b * ht
  rw [h, p_pow_two_dvd_teichmuller_sub_teichmuller_add_iff, ← hs' 0, ← ht' 0]
  simp only [teichmullerCoeff_zero, ← constantCoeff_apply, map_add, map_sub, map_mul]
  simp only [constantCoeff_apply, teichmuller_coeff_zero]

/-- **Ring homomorphisms out of `𝕎 R` are determined on Teichmüller representatives**: two ring
homomorphisms from the Witt vectors of a perfect ring of characteristic `p` to a `p`-adically
separated ring agree once they agree on every `[a]`, since the Teichmüller expansion
`x = ∑ₙ [xₙ] pⁿ` converges `p`-adically. -/
theorem ringHom_ext_teichmuller {S : Type*} [CommRing S] [IsHausdorff (Ideal.span {(p : S)}) S]
    {f g : 𝕎 R →+* S} (h : ∀ a, f (teichmuller p a) = g (teichmuller p a)) : f = g := by
  ext x
  refine IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : S)}).mpr fun n ↦ ?_
  -- `x = ∑_{i < n} [xᵢ] pⁱ + pⁿ b`, and `f`, `g` agree on the finite sum
  obtain ⟨b, hb⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul x n
  rw [hb]
  simp only [map_add, map_sum, map_mul, map_pow, map_natCast, h, SModEq.sub_mem,
    add_sub_add_left_eq_sub, ← mul_sub, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end WittVector
