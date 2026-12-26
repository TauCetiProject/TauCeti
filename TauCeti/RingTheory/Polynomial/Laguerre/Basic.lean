/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Smeval
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The generalized Laguerre polynomials

This file defines the generalized Laguerre polynomial `Polynomial.laguerre α n`, written
`Lₙ^{(α)}`, over a commutative `ℚ`-algebra `R` with parameter `α : R`, by the explicit sum
(DLMF 18.5.12)

  `Lₙ^{(α)}(X) = ∑_{k ≤ n} (-1)ᵏ (α + k + 1)_{n-k} / ((n - k)! k!) Xᵏ`,

where `(a)ₘ = a (a + 1) ⋯ (a + m - 1)` is the rising factorial, Mathlib's `ascPochhammer R m`
evaluated at `a`. The factorials are inverted in `ℚ` and act on `R` through the algebra
structure, so no division in `R` is needed and `ℝ`, `ℂ` and polynomial rings over `ℚ` are all
instances. The parameter is a ring element rather than a fixed constant because the derivative
of `Lₙ₊₁^{(α)}` is `-Lₙ^{(α+1)}`.

We record the coefficients, the degree and leading coefficient (`(-1)ⁿ / n!`, DLMF Table 18.3.1),
the first two polynomials, and the value at the origin (DLMF 18.6.1). The exact degree is the
hypothesis under which polynomial completeness arguments apply to the Laguerre family and its
orthogonality measure `x^α e^{-x} dx`.

## Main declarations

* `Polynomial.laguerre`: the generalized Laguerre polynomial `Lₙ^{(α)}`.
* `Polynomial.coeff_laguerre`: the coefficient of `Xᵏ`.
* `Polynomial.degree_laguerre`, `Polynomial.natDegree_laguerre`: `Lₙ^{(α)}` has degree `n` over
  any nontrivial `ℚ`-algebra, for every value of the parameter.
* `Polynomial.leadingCoeff_laguerre`: the leading coefficient is `(-1)ⁿ / n!`.
* `Polynomial.eval_zero_laguerre`: `Lₙ^{(α)}(0) = (α + 1)ₙ / n!`.
* `Polynomial.map_laguerre`: a ring homomorphism of `ℚ`-algebras maps `Lₙ^{(α)}` to `Lₙ^{(f α)}`,
  so for instance the real Laguerre polynomials are the complex ones restricted to `ℝ`.
* `Polynomial.eval_laguerre_natCast_sub`: the binomial form
  `L_l^{(k-l)}(x) = ∑_{s ≤ min(k, l)} C(k, s) (-x)^{l-s} / (l - s)!` for natural `k` and `l`,
  over any field of characteristic zero (Miller, *Lie Theory and Special Functions*, §4-2; adapted
  from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>), `SFVK/AffineHeisenberg/Miller.lean`,
  `laguerreExtended_eq_choose_sum`).
* `Polynomial.factorial_mul_eval_laguerre`: the binomial form
  `n! Lₙ^{(α)}(x) = ∑_{s ≤ n} C(n, s) (α + 1 + s)_{n-s} (-x)^s`.
* `Polynomial.sum_coeff_laguerre_mul_eval_laguerre`: the multiplication theorem at dilation two
  (DLMF 18.18.12 with `λ = 2`), `∑_{j ≤ k} cⱼ j! 2ʲ L_j^{(α)}(x) = (-1)^k L_k^{(α)}(2x)` with `cⱼ`
  the coefficients of `L_k^{(α)}`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>, Chapter 18:
  18.5.12 (the explicit sum), Table 18.3.1 (the leading coefficient), 18.6.1 (the value at the
  origin) and 18.18.12 (the multiplication theorem).
* G. Szegő, *Orthogonal Polynomials*, Chapter V.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The generalized Laguerre polynomial `Lₙ^{(α)}` over a commutative `ℚ`-algebra, defined by the
explicit sum `∑_{k ≤ n} (-1)ᵏ (α + k + 1)_{n-k} / ((n - k)! k!) Xᵏ` (DLMF 18.5.12). The rising
factorial `(α + k + 1)_{n-k}` is `ascPochhammer R (n - k)` evaluated at `α + k + 1`, and the
factorials are inverted in `ℚ`. The simple Laguerre polynomial is `laguerre 0 n`. -/
noncomputable def laguerre (α : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    ((-1 : R) ^ k * (((1 : ℚ) / ((n - k).factorial * k.factorial)) •
      (ascPochhammer R (n - k)).smeval (α + k + 1))) • X ^ k

/-- The coefficient of `Xᵏ` in `Lₙ^{(α)}` is `(-1)ᵏ (α + k + 1)_{n-k} / ((n - k)! k!)` for
`k ≤ n`, and `0` otherwise. -/
theorem coeff_laguerre (α : R) (n k : ℕ) :
    (laguerre α n).coeff k =
      if k ≤ n then
        (-1 : R) ^ k * (((1 : ℚ) / ((n - k).factorial * k.factorial)) •
          (ascPochhammer R (n - k)).smeval (α + k + 1))
      else 0 := by
  simp [laguerre, coeff_X_pow]

/-- The coefficient of `Xᵏ` in `Lₙ^{(α)}` for `k ≤ n`. -/
theorem coeff_laguerre_of_le (α : R) {n k : ℕ} (h : k ≤ n) :
    (laguerre α n).coeff k =
      (-1 : R) ^ k * (((1 : ℚ) / ((n - k).factorial * k.factorial)) •
        (ascPochhammer R (n - k)).smeval (α + k + 1)) := by
  simp [coeff_laguerre, h]

/-- The coefficient of `Xᵏ` in `Lₙ^{(α)}` for `k ≤ n`, with the rational factor written through
`algebraMap` and the rising factorial through `eval`, the shape used by coefficient
comparisons. -/
theorem coeff_laguerre_of_le_eq_algebraMap_mul_eval (α : R) {n k : ℕ} (h : k ≤ n) :
    (laguerre α n).coeff k =
      (-1 : R) ^ k * algebraMap ℚ R (1 / ((n - k).factorial * k.factorial)) *
        (ascPochhammer R (n - k)).eval (α + k + 1) := by
  rw [coeff_laguerre_of_le α h, Algebra.smul_def, eval_eq_smeval, mul_assoc]

/-- The coefficients of `Lₙ^{(α)}` vanish above degree `n`. -/
@[simp]
theorem coeff_laguerre_of_lt (α : R) {n k : ℕ} (h : n < k) : (laguerre α n).coeff k = 0 := by
  simp [coeff_laguerre, h.not_ge]

theorem natDegree_laguerre_le (α : R) (n : ℕ) : (laguerre α n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hk => coeff_laguerre_of_lt α (by exact_mod_cast hk)

theorem degree_laguerre_le (α : R) (n : ℕ) : (laguerre α n).degree ≤ n :=
  degree_le_of_natDegree_le (natDegree_laguerre_le α n)

/-- The coefficient of `Xⁿ` in `Lₙ^{(α)}` is `(-1)ⁿ / n!`, independently of the parameter. -/
@[simp]
theorem coeff_laguerre_self (α : R) (n : ℕ) :
    (laguerre α n).coeff n = algebraMap ℚ R ((-1) ^ n / n.factorial) := by
  rw [coeff_laguerre_of_le α le_rfl, Nat.sub_self, ascPochhammer_zero, ← C_1, smeval_C,
    Algebra.smul_def, Algebra.smul_def]
  simp [div_eq_mul_inv, mul_comm]

/-- Over a nontrivial `ℚ`-algebra the coefficient `(-1)ⁿ / n!` of `Xⁿ` in `Lₙ^{(α)}` is nonzero. -/
theorem coeff_laguerre_self_ne_zero [Nontrivial R] (α : R) (n : ℕ) :
    (laguerre α n).coeff n ≠ 0 := by
  rw [coeff_laguerre_self, map_ne_zero_iff _ (algebraMap ℚ R).injective]
  exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (by positivity)

/-- `Lₙ^{(α)}` has natural degree `n` for every value of the parameter `α`. -/
@[simp]
theorem natDegree_laguerre [Nontrivial R] (α : R) (n : ℕ) : (laguerre α n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_laguerre_le α n) (coeff_laguerre_self_ne_zero α n)

/-- `Lₙ^{(α)}` has degree `n` for every value of the parameter `α`, including the negative
integers. -/
@[simp]
theorem degree_laguerre [Nontrivial R] (α : R) (n : ℕ) : (laguerre α n).degree = n :=
  degree_eq_of_le_of_coeff_ne_zero (degree_laguerre_le α n) (coeff_laguerre_self_ne_zero α n)

/-- The leading coefficient of `Lₙ^{(α)}` is `(-1)ⁿ / n!` (DLMF Table 18.3.1). -/
@[simp]
theorem leadingCoeff_laguerre (α : R) (n : ℕ) :
    (laguerre α n).leadingCoeff = algebraMap ℚ R ((-1) ^ n / n.factorial) := by
  nontriviality R
  rw [leadingCoeff, natDegree_laguerre, coeff_laguerre_self]

/-- A ring homomorphism `f` between `ℚ`-algebras maps `Lₙ^{(α)}` to `Lₙ^{(f α)}`. -/
@[simp]
theorem map_laguerre {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (α : R) (n : ℕ) :
    (laguerre α n).map f = laguerre (f α) n := by
  ext k
  rw [coeff_map]
  rcases le_or_gt k n with h | h
  · rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval _ h,
      coeff_laguerre_of_le_eq_algebraMap_mul_eval _ h, map_mul, map_mul, map_pow, map_neg,
      map_one, RingHom.map_rat_algebraMap, ← eval_map_apply, ascPochhammer_map]
    simp
  · simp [h]

/-- `L₀^{(α)} = 1`. -/
@[simp]
theorem laguerre_zero (α : R) : laguerre α 0 = 1 := by
  simp [laguerre]

/-- `L₁^{(α)} = α + 1 - X`. -/
@[simp]
theorem laguerre_one (α : R) : laguerre α 1 = C (α + 1) - X := by
  simp [laguerre, Finset.sum_range_succ, smul_eq_C_mul, sub_eq_add_neg]

/-- The value of `Lₙ^{(α)}` at the origin is `(α + 1)ₙ / n!` (DLMF 18.6.1). -/
theorem eval_zero_laguerre (α : R) (n : ℕ) :
    (laguerre α n).eval 0 = ((1 : ℚ) / n.factorial) • (ascPochhammer R n).smeval (α + 1) := by
  simp [← coeff_zero_eq_eval_zero, coeff_laguerre_of_le α (Nat.zero_le n)]

/-- The simple Laguerre polynomials take the value `1` at the origin: `Lₙ^{(0)}(0) = 1`. -/
@[simp]
theorem eval_zero_laguerre_zero_left (n : ℕ) : (laguerre (0 : R) n).eval 0 = 1 := by
  -- `Lₙ^{(0)}(0) = (1 / n!) • (1)ₙ = (1 / n!) • n!`, and `1 / n! * n! = 1` in `ℚ`
  have h : (1 : ℚ) / n.factorial * n.factorial = 1 :=
    div_mul_cancel₀ 1 (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  rw [eval_zero_laguerre, zero_add, ← eval_eq_smeval, ascPochhammer_eval_one]
  rw [Algebra.smul_def, ← map_natCast (algebraMap ℚ R), ← map_mul, h, map_one]

open scoped Nat in
/-- **The binomial form of `L_l^{(k-l)}`**: over a field of characteristic zero, for natural
numbers `k` and `l`,
`L_l^{(k-l)}(x) = ∑_{s ≤ min(k, l)} C(k, s) (-x)^{l-s} / (l - s)!`. -/
theorem eval_laguerre_natCast_sub {K : Type*} [Field K] [CharZero K] (k l : ℕ) (x : K) :
    (laguerre ((k : K) - l) l).eval x =
      ∑ s ∈ Finset.range (min k l + 1), (k.choose s : K) * (-x) ^ (l - s) / (l - s)! := by
  have hdeg : (laguerre ((k : K) - l) l).natDegree < l + 1 :=
    Nat.lt_succ_of_le (natDegree_laguerre_le _ l)
  rw [eval_eq_sum_range' hdeg, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  -- the coefficient of `x^{l-s}`, with `(k - s + 1)_s = k (k - 1) ⋯ (k - s + 1)`
  have hterm (s : ℕ) (hs : s ≤ l) :
      (laguerre ((k : K) - l) l).coeff (l - s) * x ^ (l - s) =
        (k.choose s : K) * (-x) ^ (l - s) / (l - s)! := by
    have hls : l - (l - s) = s := by omega
    have hpoch : (ascPochhammer K s).eval ((k : K) - l + ((l - s : ℕ) : K) + 1) =
        (k.descFactorial s : K) := by
      rw [Nat.cast_sub hs, show (k : K) - l + (l - s) + 1 = (k : K) - s + 1 by ring,
        ← descPochhammer_eval_eq_ascPochhammer, descPochhammer_eval_eq_descFactorial]
    rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval _ (Nat.sub_le l s), hls, hpoch,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hsf : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    have hlf : ((l - s)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (l - s).factorial_ne_zero
    simp only [map_div₀, map_one, map_mul, map_natCast, neg_pow x]
    push_cast
    field_simp
  have hsubset : Finset.range (min k l + 1) ⊆ Finset.range (l + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))
  rw [← Finset.sum_subset hsubset]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have := Finset.mem_range.mp hs
    exact hterm s (by omega)
  · intro s hs hs'
    have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hks : k < s := by simp only [Finset.mem_range] at hs'; omega
    rw [hterm s hsl, Nat.choose_eq_zero_of_lt hks]
    simp

open scoped Nat in
/-- **The binomial form of `n! Lₙ^{(α)}`**: over a commutative `ℚ`-algebra,
`n! Lₙ^{(α)}(x) = ∑_{s ≤ n} C(n, s) (α + 1 + s)_{n-s} (-x)^s`. -/
theorem factorial_mul_eval_laguerre (α x : R) (n : ℕ) :
    (n ! : R) * (laguerre α n).eval x =
      ∑ s ∈ Finset.range (n + 1),
        (n.choose s : R) * (ascPochhammer R (n - s)).eval (α + 1 + s) * (-x) ^ s := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_laguerre_le α n)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  -- `n! / ((n - s)! s!) = C(n, s)` in `ℚ`
  have hc : (n ! : ℚ) * (1 / ((n - s)! * s !)) = n.choose s := by
    rw [Nat.cast_choose ℚ hsn]
    field_simp
  rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval _ hsn, neg_pow x, add_right_comm α 1,
    ← map_natCast (algebraMap ℚ R) (n.choose s), ← hc, map_mul, map_natCast]
  ring

open scoped Nat in
/-- The rational identity behind `Polynomial.sum_coeff_laguerre_mul_eval_laguerre`:
`∑_{i ≤ m} (-1)^{l+i} (l+i)! 2^{l+i} (-1)^l / ((m-i)! (l+i)! i! l!) = (-1)^m 2^l / (m! l!)`,
the binomial expansion of `(1 - 2)^m`. -/
private theorem sum_neg_one_pow_mul_two_pow_div (l m : ℕ) :
    ∑ i ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ (l + i) * (1 / ((m - i)! * (l + i)!)) * ((l + i)! * 2 ^ (l + i)) *
        ((-1) ^ l * (1 / (i ! * l !))) =
      (-1) ^ m * (1 / (m ! * l !)) * 2 ^ l := by
  have hsq : ((-1 : ℚ) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ (l + i) * (1 / ((m - i)! * (l + i)!)) * ((l + i)! * 2 ^ (l + i)) *
          ((-1) ^ l * (1 / (i ! * l !))) =
        2 ^ l / (m ! * l !) * ((-2) ^ i * 1 ^ (m - i) * m.choose i) := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Nat.cast_choose ℚ him, show (-2 : ℚ) ^ i = (-1) ^ i * 2 ^ i by rw [← mul_pow]; norm_num,
      pow_add, pow_add]
    field_simp
    linear_combination hsq
  have hbin := (Commute.one_right (-2 : ℚ)).add_pow m
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hbin]
  norm_num
  ring

open scoped Nat in
/-- **The Laguerre multiplication theorem at dilation two** (DLMF 18.18.12 with `λ = 2`): with
`cⱼ` the coefficient of `Xʲ` in `L_k^{(α)}`,
`∑_{j ≤ k} cⱼ j! 2ʲ L_j^{(α)}(x) = (-1)^k L_k^{(α)}(2x)` over every commutative `ℚ`-algebra. -/
theorem sum_coeff_laguerre_mul_eval_laguerre (α x : R) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (laguerre α k).coeff j * (j ! * 2 ^ j) * (laguerre α j).eval x =
      (-1) ^ k * (laguerre α k).eval (2 * x) := by
  have hdeg {j : ℕ} (hj : j ∈ Finset.range (k + 1)) : (laguerre α j).natDegree < k + 1 :=
    (natDegree_laguerre_le α j).trans_lt (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [eval_eq_sum_range' (hdeg hj), Finset.mul_sum],
    Finset.sum_comm, eval_eq_sum_range' (hdeg (Finset.self_mem_range_succ k)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  suffices key : ∑ j ∈ Finset.range (l + m + 1),
      (laguerre α (l + m)).coeff j * j ! * 2 ^ j * (laguerre α j).coeff l =
        (-1) ^ (l + m) * (laguerre α (l + m)).coeff l * 2 ^ l by
    rw [mul_pow]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, key]
  -- Only the indices `j = l + i` with `i ≤ m` contribute.
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le l) (by omega),
    Finset.sum_eq_zero fun j hj ↦ by
      rw [coeff_laguerre_of_lt α (Finset.mem_Ico.1 hj).2, mul_zero],
    zero_add, Finset.sum_Ico_eq_sum_range, show l + m + 1 - l = m + 1 by omega]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (laguerre α (l + m)).coeff (l + i) * (l + i)! * 2 ^ (l + i) *
          (laguerre α (l + i)).coeff l =
        algebraMap ℚ R ((-1) ^ (l + i) * (1 / ((m - i)! * (l + i)!)) *
          ((l + i)! * 2 ^ (l + i)) * ((-1) ^ l * (1 / (i ! * l !)))) *
            (ascPochhammer R m).eval (α + l + 1) := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    -- `(α + l + 1)ᵢ (α + l + i + 1)_{m-i} = (α + l + 1)ₘ`
    have hpoch := congrArg (eval (α + l + 1)) (ascPochhammer_mul (S := R) i (m - i))
    rw [eval_mul, eval_comp, eval_add, eval_X, eval_natCast, Nat.add_sub_cancel' him,
      show α + l + 1 + i = α + ((l + i : ℕ) : R) + 1 by push_cast; ring] at hpoch
    rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval _ (by omega),
      coeff_laguerre_of_le_eq_algebraMap_mul_eval _ (by omega), Nat.add_sub_add_left,
      Nat.add_sub_cancel_left, ← hpoch]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, sum_neg_one_pow_mul_two_pow_div,
    coeff_laguerre_of_le_eq_algebraMap_mul_eval _ (by omega), Nat.add_sub_cancel_left]
  have hsq : ((-1 : R) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat]
  linear_combination (-(algebraMap ℚ R (1 / (m ! * l !)) * 2 ^ l * (-1) ^ m *
    (ascPochhammer R m).eval (α + l + 1))) * hsq

end Polynomial
