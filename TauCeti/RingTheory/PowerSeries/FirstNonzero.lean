/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.LinearRecurrence
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Reciprocity

/-!
# The first nonzero values of a sequence with a linear recurrence

Let `F` and `Q` be power series over a semiring whose product `Q * F` is a polynomial `P ≠ 0`. If
the constant coefficient `Q₀` of `Q` is not a left zero divisor, then the first nonzero coefficient
of `F` is the one at the least exponent `r` of `P`, and the product of `Q₀` and this coefficient is
the trailing coefficient of `P`.

Now let `Q` be a polynomial of degree `d` over a semiring, let `f` be a function on `ℤ` that
satisfies the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`, and let
`Q * ∑_{n ≥ 0} f(n) Xⁿ = P ≠ 0`. If `Q(0)` is not a left zero divisor, the above says that `r` is
the least `n ≥ 0` with `f(n) ≠ 0`. If the leading coefficient `a` of `Q` is not a left zero divisor,
then the least `n ≥ 1` with `f(-n) ≠ 0` is `s = d - deg P`, and over a ring `a f(-s)` is the
negative of the leading coefficient of `P`: by Popoviciu's reciprocity, the product of the
reflection `x ^ d Q(1/x)` and `∑_{n ≥ 1} f(-n) Xⁿ` is an additive inverse of `x ^ d P(1/x)`.

For example, `f(n) = (n + 2)(n + 1) / 2` has `Q = (1 - X) ^ 3` and `P = 1`, so `r = 0` and `s = 3`:
`f` vanishes at `-1` and `-2`, and `f(-3) = 1`.

## Main results

* `PowerSeries.order_eq_trailingDegree_of_mul_eq_coe`: the order of `F` is the least exponent of
  `P`.
* `PowerSeries.isLeast_coeff_ne_zero_natTrailingDegree` and
  `PowerSeries.constantCoeff_mul_coeff_natTrailingDegree`: the first nonzero coefficient of `F`.
* `TauCeti.isLeast_apply_neg_ne_zero_natDegree_sub` and
  `TauCeti.leadingCoeff_mul_apply_natDegree_sub`: the first nonzero value at a negative integer.
* `TauCeti.apply_eq_zero_of_natDegree_sub_lt_of_lt_natTrailingDegree`: `f` vanishes at the integers
  strictly between `-s` and `r`.
* `TauCeti.eq_zero_iff_of_coe_mul_mk_eq`: if neither `Q(0)` nor `a` is a left zero divisor, then
  `f = 0` if and only if `P = 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Corollary 4.2.4 (i) and (ii),
  pp. 541–542 of the author's version. There the value in (ii) is printed with the coefficient of
  `X ^ s` in `P` in place of that of `X ^ (d - s)`.
* The statements are adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/RationalSeries/RecurrenceSymmetry.lean`, where they are over a field and
  for `Q(0) = 1`: the first nonzero values from `isLeast_apply_ne_zero_natTrailingDegree` and
  `isLeast_apply_neg_ne_zero_natDegree_sub`, the vanishing between them, with its proof, from
  `symm_apply_eq_zero_of_neg_lt_of_lt`, and `TauCeti.eq_zero_iff_of_coe_mul_mk_eq` from
  `symm_ne_zero_of_ne_zero`.
-/

public section

open Finset
open scoped Polynomial

namespace PowerSeries

variable {R : Type*} [Semiring R] {P : R[X]} {Q F : R⟦X⟧}

/-- If the constant coefficient of `Q` is not a left zero divisor and `Q * F` is the polynomial `P`,
then the order of `F` is the least exponent of `P`. Both are `⊤` if `P = 0`. -/
theorem order_eq_trailingDegree_of_mul_eq_coe (h : Q * F = P)
    (hQ : constantCoeff Q ∈ nonZeroDivisorsLeft R) : F.order = P.trailingDegree := by
  rw [← order_mul_of_constantCoeff_mem_nonZeroDivisorsLeft hQ, h]
  obtain rfl | hP := eq_or_ne P 0
  · simp
  rw [Polynomial.trailingDegree_eq_natTrailingDegree hP]
  exact order_eq_nat.2 ⟨by simpa using hP, fun i hi ↦ by
    simpa using Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi⟩

/-- If the constant coefficient `Q₀` of `Q` is not a left zero divisor and `Q * F` is the polynomial
`P`, then the product of `Q₀` and the coefficient of `F` at the least exponent of `P` is the
trailing coefficient of `P`. -/
theorem constantCoeff_mul_coeff_natTrailingDegree (h : Q * F = P)
    (hQ : constantCoeff Q ∈ nonZeroDivisorsLeft R) :
    constantCoeff Q * coeff P.natTrailingDegree F = P.trailingCoeff := by
  rw [← coeff_mul_eq_constantCoeff_mul_coeff_of_le_order, h, Polynomial.coeff_coe,
    Polynomial.trailingCoeff]
  exact Polynomial.natTrailingDegree_le_trailingDegree.trans
    (order_eq_trailingDegree_of_mul_eq_coe h hQ).ge

/-- If the constant coefficient of `Q` is not a left zero divisor and `Q * F` is the polynomial
`P ≠ 0`, then the least index of a nonzero coefficient of `F` is the least exponent of `P`. -/
theorem isLeast_coeff_ne_zero_natTrailingDegree (h : Q * F = P)
    (hQ : constantCoeff Q ∈ nonZeroDivisorsLeft R) (hP : P ≠ 0) :
    IsLeast {n | coeff n F ≠ 0} P.natTrailingDegree := by
  have hF := order_eq_trailingDegree_of_mul_eq_coe h hQ
  rw [Polynomial.trailingDegree_eq_natTrailingDegree hP] at hF
  exact ⟨(order_eq_nat.1 hF).1, fun n hn ↦ Nat.cast_le.1 (hF.ge.trans (order_le n hn))⟩

end PowerSeries

namespace TauCeti

open PowerSeries

section Semiring

variable {R : Type*} [Semiring R] {P Q : R[X]} {f : ℤ → R}

/-- If the leading coefficient of `Q` is not a left zero divisor, then the order of
`∑_{n ≥ 1} f(-n) Xⁿ` is that of `x ^ d P(1/x)`, where `d` is the degree of `Q`: by Popoviciu's
reciprocity, `x ^ d Q(1/x)` times this series is an additive inverse of `x ^ d P(1/x)`. -/
private theorem order_negSeries_eq
    (hf : ∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0)
    (h : (Q : R⟦X⟧) * mk (fun n : ℕ ↦ f n) = P) (hQ : Q.leadingCoeff ∈ nonZeroDivisorsLeft R) :
    (negSeries f).order = (P.reflect Q.natDegree : R⟦X⟧).order := by
  have key := coe_reflect_mul_negSeries_add_coe_reflect le_rfl hf h
  rw [← order_mul_of_constantCoeff_mem_nonZeroDivisorsLeft (g := (Q.reflect Q.natDegree : R⟦X⟧))
    (by simpa using hQ)]
  refine le_antisymm (le_order _ _ fun i hi ↦ ?_) (le_order _ _ fun i hi ↦ ?_)
  all_goals simpa [coeff_of_lt_order i hi] using congrArg (coeff i) key

/-- Let `f` satisfy the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`, where
`d = deg Q`, and let `Q * ∑_{n ≥ 0} f(n) Xⁿ = P`. If neither `Q(0)` nor the leading coefficient of
`Q` is a left zero divisor, then `f` vanishes on `ℤ` if and only if `P = 0`. -/
theorem eq_zero_iff_of_coe_mul_mk_eq
    (hf : ∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0)
    (h : (Q : R⟦X⟧) * mk (fun n : ℕ ↦ f n) = P) (hQ₀ : Q.coeff 0 ∈ nonZeroDivisorsLeft R)
    (hQ : Q.leadingCoeff ∈ nonZeroDivisorsLeft R) : f = 0 ↔ P = 0 := by
  constructor
  · rintro rfl
    rw [← Polynomial.coe_eq_zero_iff, ← h]
    ext n
    simp [coeff_mul]
  · rintro rfl
    have hF : mk (fun n : ℕ ↦ f n) = 0 := by
      simpa using order_eq_trailingDegree_of_mul_eq_coe h (by simpa using hQ₀)
    have hG : negSeries f = 0 := by simpa using order_negSeries_eq hf h hQ
    ext n
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using congrArg (coeff m) hF
    · obtain rfl | hm := eq_or_ne m 0
      · simpa using congrArg (coeff 0) hF
      · simpa [coeff_negSeries, hm] using congrArg (coeff m) hG

/-- The numerator `P ≠ 0` has degree less than `d = deg Q`, and the order of `∑_{n ≥ 1} f(-n) Xⁿ` is
`d - deg P`. -/
private theorem natDegree_lt_and_order_negSeries
    (hf : ∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0)
    (h : (Q : R⟦X⟧) * mk (fun n : ℕ ↦ f n) = P) (hQ : Q.leadingCoeff ∈ nonZeroDivisorsLeft R)
    (hP : P ≠ 0) :
    P.natDegree < Q.natDegree ∧ (negSeries f).order = (Q.natDegree - P.natDegree : ℕ) := by
  have hdeg : P.natDegree < Q.natDegree := (Polynomial.natDegree_lt_iff_degree_lt hP).2 <|
    (degree_lt_iff_of_coe_mul_mk_eq le_rfl h).2 (sum_coeff_mul_natCast_eq_zero fun n ↦ hf n)
  refine ⟨hdeg, (order_negSeries_eq hf h hQ).trans (order_eq_nat.2 ⟨?_, fun i hi ↦ ?_⟩)⟩
  · simpa [Polynomial.coeff_reflect, Nat.sub_sub_self hdeg.le] using hP
  · rw [Polynomial.coeff_coe, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Let `f` satisfy the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`, where
`d = deg Q`, and let `Q * ∑_{n ≥ 0} f(n) Xⁿ = P` with `P ≠ 0`. If the leading coefficient of `Q` is
not a left zero divisor, then the least `n ≥ 1` with `f(-n) ≠ 0` is `deg Q - deg P`. -/
theorem isLeast_apply_neg_ne_zero_natDegree_sub
    (hf : ∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0)
    (h : (Q : R⟦X⟧) * mk (fun n : ℕ ↦ f n) = P) (hQ : Q.leadingCoeff ∈ nonZeroDivisorsLeft R)
    (hP : P ≠ 0) :
    IsLeast {n : ℕ | 1 ≤ n ∧ f (-n) ≠ 0} (Q.natDegree - P.natDegree) := by
  have hord := (natDegree_lt_and_order_negSeries hf h hQ hP).2
  have key : IsLeast {n | coeff n (negSeries f) ≠ 0} (Q.natDegree - P.natDegree) :=
    ⟨(order_eq_nat.1 hord).1, fun n hn ↦ Nat.cast_le.1 (hord.ge.trans (order_le n hn))⟩
  simpa [coeff_negSeries, Nat.one_le_iff_ne_zero] using key

/-- Let `f` satisfy the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`, where
`d = deg Q`, and let `Q * ∑_{n ≥ 0} f(n) Xⁿ = P`. If neither `Q(0)` nor the leading coefficient of
`Q` is a left zero divisor, then `f` vanishes at the integers strictly between `deg P - deg Q` and
the least exponent of `P`. -/
theorem apply_eq_zero_of_natDegree_sub_lt_of_lt_natTrailingDegree
    (hf : ∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0)
    (h : (Q : R⟦X⟧) * mk (fun n : ℕ ↦ f n) = P) (hQ₀ : Q.coeff 0 ∈ nonZeroDivisorsLeft R)
    (hQ : Q.leadingCoeff ∈ nonZeroDivisorsLeft R) (n : ℤ) (h₁ : P.natDegree - Q.natDegree < n)
    (h₂ : n < P.natTrailingDegree) : f n = 0 := by
  obtain rfl | hP := eq_or_ne P 0
  · rw [(eq_zero_iff_of_coe_mul_mk_eq hf h hQ₀ hQ).2 rfl, Pi.zero_apply]
  by_contra hn
  obtain hn0 | hn0 := le_or_gt 0 n
  · lift n to ℕ using hn0
    have := (isLeast_coeff_ne_zero_natTrailingDegree h (by simpa using hQ₀) hP).2
      (show n ∈ _ by simpa using hn)
    omega
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn0.le
    have := (isLeast_apply_neg_ne_zero_natDegree_sub hf h hQ hP).2 ⟨by omega, hn⟩
    omega

end Semiring

/-- Let `f` satisfy the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`, where
`d = deg Q`, and let `Q * ∑_{n ≥ 0} f(n) Xⁿ = P`. If the leading coefficient of `Q` is not a left
zero divisor, then the product of this coefficient and `f(deg P - deg Q)` is the negative of the
leading coefficient of `P`. For `P ≠ 0`, `deg P - deg Q` is the greatest negative integer at which
`f` is nonzero. -/
theorem leadingCoeff_mul_apply_natDegree_sub {R : Type*} [Ring R] {P Q : R[X]} {f : ℤ → R}
    (hf : ∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0)
    (h : (Q : R⟦X⟧) * mk (fun n : ℕ ↦ f n) = P) (hQ : Q.leadingCoeff ∈ nonZeroDivisorsLeft R) :
    Q.leadingCoeff * f (P.natDegree - Q.natDegree) = -P.leadingCoeff := by
  obtain rfl | hP := eq_or_ne P 0
  · obtain hd | hd := Nat.eq_zero_or_pos Q.natDegree
    · simpa [hd, Polynomial.leadingCoeff] using hf 0
    · have hG : negSeries f = 0 := by simpa using order_negSeries_eq hf h hQ
      have := congrArg (coeff Q.natDegree) hG
      rw [coeff_negSeries, ite_eq_right hd.ne'] at this
      simp [this]
  · obtain ⟨hdeg, hord⟩ := natDegree_lt_and_order_negSeries hf h hQ hP
    have key := congrArg (coeff (Q.natDegree - P.natDegree))
      (coe_reflect_mul_negSeries le_rfl hf h)
    rw [coeff_mul_eq_constantCoeff_mul_coeff_of_le_order hord.ge, coeff_negSeries,
      ite_eq_right (Nat.sub_pos_of_lt hdeg).ne'] at key
    simpa [Polynomial.coeff_reflect, Nat.sub_sub_self hdeg.le, Nat.cast_sub hdeg.le] using key

end TauCeti
