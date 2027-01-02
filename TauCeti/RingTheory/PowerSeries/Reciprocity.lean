/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.LinearRecurrence
import TauCeti.RingTheory.PowerSeries.PolynomialSequence
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Popoviciu's reciprocity for linear recurrences on `ℤ`

Let `Q = ∑ Qᵢ Xⁱ` be a polynomial of degree at most `d` over a ring `R`, and let `f : ℤ → R` satisfy
the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`. Put
`F = ∑_{n ≥ 0} f(n) Xⁿ` and `G = ∑_{n ≥ 1} f(-n) Xⁿ`. Over a field, if `Q ≠ 0`, both series are
rational functions, and Popoviciu's reciprocity says that `G(x) = -F(1/x)`
(`TauCeti.ratFunc_negSeries`, in `TauCeti.RingTheory.PowerSeries.Rational.Reciprocity`). This file
proves the form with denominators cleared, over every ring: if `Q * F` is the polynomial `P`, then
the product of the reflection `x ^ d Q(1/x)` and `G` is the negative of the reflection
`x ^ d P(1/x)`. Over a semiring, the sum of these two is `0`. The reflection of a polynomial at `d`
is `Polynomial.reflect d`.

For `Q = (1 - X ^ N) ^ k` the recurrence says that the forward difference with step `N` of order `k`
of `f` vanishes. For `N = 1` and `k = p + 1` this holds for the values of a polynomial of degree at
most `p`, and the reciprocity computes the generating function of its values at the negative
integers.

## Main definitions

* `TauCeti.negSeries`: the power series `∑_{n ≥ 1} f(-n) Xⁿ` of a function `f` on `ℤ`.

## Main results

* `TauCeti.X_pow_mul_mk_eq_X_pow_mul_negSeries_iff`: an equality of shifts of the series `F` of `f`
  and `G` of `g` is a relation `f(n) = g(m - n)`.
* `TauCeti.coe_reflect_mul_negSeries_add_coe_reflect`: Popoviciu's reciprocity over a semiring, with
  denominators cleared.
* `TauCeti.coe_reflect_mul_negSeries`: Popoviciu's reciprocity, with denominators cleared.
  `TauCeti.exists_coe_mul_mk_eq_and_coe_reflect_mul_negSeries_eq`: the polynomial `P` exists, with
  degree less than `d`.
* `TauCeti.one_sub_X_pow_pow_mul_negSeries`: the case of functions on `ℤ` with vanishing forward
  difference with step `N` of order `k`; `TauCeti.one_sub_X_pow_mul_negSeries` is the form for step
  `1` and order `p + 1`.
* `TauCeti.one_sub_X_pow_mul_negSeries_eval`: the case of polynomials.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 4.2.3 and
  Lemma 3.15.11.
* M. Beck and R. Sanyal, *Combinatorial Reciprocity Theorems* (2018), Theorem 4.1.6, p. 111.
* The definition of `TauCeti.negSeries`, the statement of `TauCeti.coe_reflect_mul_negSeries` and
  the plan of the proof of `TauCeti.coe_reflect_mul_negSeries_add_coe_reflect`, which implies it,
  are adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `negSeries` in
  `EnumerativeCombinatorics/Definitions.lean` and `negSeries_mul_reflect_natDegree_eq_neg_reflect`
  in `EnumerativeCombinatorics/RationalSeries/Reciprocity.lean`. The existence of `P` in
  `TauCeti.exists_coe_mul_mk_eq_and_coe_reflect_mul_negSeries_eq` is adapted from
  `exists_degree_lt_natDegree_mk_mul_eq_of_satisfiesRecurrenceInt` in the same file. The statement
  of `TauCeti.one_sub_X_pow_mul_negSeries_eval` is adapted from `mk_eval_neg_mul_one_sub_X_pow` in
  `EnumerativeCombinatorics/PPartition/Reciprocity.lean`. The statement of
  `TauCeti.X_pow_mul_mk_eq_X_pow_mul_negSeries_iff` generalises a step of
  `symm_ite_iff_of_forall_eq_zero` in
  `EnumerativeCombinatorics/RationalSeries/RecurrenceSymmetry.lean`, there for `g` a multiple of
  `f`.
-/

public section

open Finset fwdDiff
open scoped Polynomial

namespace TauCeti

open PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- The power series `∑_{n ≥ 1} f(-n) Xⁿ` of the values of `f : ℤ → R` at the negative integers. Its
constant coefficient is `0`. -/
def negSeries (f : ℤ → R) : R⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else f (-n)

/-- The coefficients of the series of the values at the negative integers. -/
theorem coeff_negSeries (f : ℤ → R) (n : ℕ) :
    coeff n (negSeries f) = if n = 0 then 0 else f (-n) :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_negSeries (f : ℤ → R) : constantCoeff (negSeries f) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_negSeries]

@[simp]
theorem coeff_succ_negSeries (f : ℤ → R) (n : ℕ) :
    coeff (n + 1) (negSeries f) = f (-(n + 1)) := by
  simp [coeff_negSeries]

/-- The series of the values at the negative integers is `X` times the series with coefficients
`f(-1), f(-2), …`. -/
theorem negSeries_eq_X_mul_mk (f : ℤ → R) : negSeries f = X * mk fun n ↦ f (-(n + 1)) := by
  ext n
  cases n <;> simp [coeff_succ_X_mul]

/-- Adding the constant term `f(0)` gives the generating function of `n ↦ f(-n)` on `ℕ`. -/
theorem C_add_negSeries (f : ℤ → R) : C (f 0) + negSeries f = mk fun n ↦ f (-n) := by
  ext n
  cases n <;> simp

@[simp]
theorem negSeries_zero : negSeries (0 : ℤ → R) = 0 := by
  ext n
  simp [coeff_negSeries]

@[simp]
theorem negSeries_add (f g : ℤ → R) : negSeries (f + g) = negSeries f + negSeries g := by
  ext n
  cases n <;> simp

@[simp]
theorem negSeries_smul {S : Type*} [Semiring S] [Module S R] (c : S) (f : ℤ → R) :
    negSeries (c • f) = c • negSeries f := by
  ext n
  cases n <;> simp

/-- The series of the values at the negative integers commutes with ring homomorphisms. -/
@[simp]
theorem map_negSeries {S : Type*} [Semiring S] (φ : R →+* S) (f : ℤ → R) :
    (negSeries f).map φ = negSeries (φ ∘ f) := by
  ext n
  cases n <;> simp

/-- Let `s ≥ 1`, let `f` vanish at the integers strictly between `-s` and `0`, and let `g` vanish at
the integers `n` with `0 ≤ n < r`. Then `X ^ s * ∑_{n ≥ 0} f(n) Xⁿ = X ^ r * ∑_{n ≥ 1} g(-n) Xⁿ` if
and only if `f(n) = g(r - s - n)` for every integer `n > -s`. -/
theorem X_pow_mul_mk_eq_X_pow_mul_negSeries_iff {f g : ℤ → R} {r s : ℕ} (hs : 1 ≤ s)
    (hf : ∀ n : ℤ, -s < n → n < 0 → f n = 0) (hg : ∀ n : ℤ, 0 ≤ n → n < r → g n = 0) :
    X ^ s * mk (fun n : ℕ ↦ f n) = X ^ r * negSeries g ↔
      ∀ n : ℤ, -s < n → f n = g (r - s - n) := by
  have hl (k : ℕ) (hk : 1 ≤ k) : coeff k (X ^ s * mk (fun n : ℕ ↦ f n)) = f (k - s) := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_mk, Nat.cast_sub h]
    · exact (hf _ (by omega) (by omega)).symm
  have hr (k : ℕ) (hk : 1 ≤ k) : coeff k (X ^ r * negSeries g) = g (r - k) := by
    rw [coeff_X_pow_mul', coeff_negSeries]
    split_ifs with h h0
    · exact (hg _ (by omega) (by omega)).symm
    · rw [Nat.cast_sub h, neg_sub]
    · exact (hg _ (by omega) (by omega)).symm
  constructor
  · intro h n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k - s := ⟨(n + s).toNat, by omega⟩
    rw [sub_sub_sub_cancel_right, ← hl k (by omega), ← hr k (by omega), h]
  · intro h
    ext k
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · simp [Nat.one_le_iff_ne_zero.1 hs]
    · rw [hl k hk, hr k hk, h _ (by omega), sub_sub_sub_cancel_right]

/-- Multiplication by a reflected polynomial: the terms of the coefficient of `X ^ n` are
`Qᵢ f(-n + d - i)`, for the indices `i ≤ d` at which the argument of `f` is negative. -/
private theorem coeff_coe_reflect_mul_negSeries {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d)
    (f : ℤ → R) (n : ℕ) : coeff n ((Q.reflect d : R⟦X⟧) * negSeries f) =
      ∑ i ∈ range (d + 1), if d < n + i then Q.coeff i * f (-n + d - i) else 0 := by
  have hQ' := Nat.lt_succ_of_le (Polynomial.natDegree_reflect_le_of_natDegree_le hQ)
  rw [coeff_coe_mul_eq_sum _ _ hQ', ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [Nat.succ_sub_one, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le d i),
    Nat.sub_sub_self hi, coeff_X_pow_mul', coeff_negSeries]
  split_ifs <;> first | omega | simp | (congr 2; omega)

/-- **Popoviciu's reciprocity over a semiring**, with denominators cleared. Let `Q` be a polynomial
of degree at most `d` and let `f` be a function on `ℤ` with `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for
every integer `n`. If `Q * ∑_{n ≥ 0} f(n) Xⁿ` is the polynomial `P`, then the product of the
reflection `x ^ d Q(1/x)` and `∑_{n ≥ 1} f(-n) Xⁿ` is an additive inverse of the reflection
`x ^ d P(1/x)`. -/
theorem coe_reflect_mul_negSeries_add_coe_reflect {Q P : R[X]} {d : ℕ} {f : ℤ → R}
    (hQ : Q.natDegree ≤ d)
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0)
    (hP : (Q : R⟦X⟧) * mk (fun n : ℕ ↦ f n) = P) :
    (Q.reflect d : R⟦X⟧) * negSeries f + (P.reflect d : R⟦X⟧) = 0 := by
  ext n
  -- The coefficient of `X ^ n` in `x ^ d P(1/x)` consists of the terms of the recurrence at `-n`
  -- in which the argument of `f` is nonnegative.
  have hPn : (P.reflect d).coeff n =
      ∑ i ∈ range (d + 1), if d < n + i then 0 else Q.coeff i * f (-n + d - i) := by
    rw [Polynomial.coeff_reflect, ← Polynomial.coeff_coe, ← hP]
    obtain hn | hn := le_or_gt n d
    · rw [Polynomial.revAt_le hn, coeff_coe_mul_eq_sum _ _ (Nat.lt_succ_of_le hQ)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [coeff_X_pow_mul', coeff_mk]
      split_ifs <;> first | omega | simp | (congr 2; omega)
    · rw [Polynomial.revAt_eq_self_of_lt hn, sum_eq_zero fun i _ ↦ ite_eq_left (by omega)]
      exact (coeff_coe_mul_mk_eq_zero_iff hQ _).2 (sum_coeff_mul_natCast_eq_zero fun m ↦ hf m)
        n hn.le
  rw [map_add, Polynomial.coeff_coe, hPn, coeff_coe_reflect_mul_negSeries hQ, ← sum_add_distrib,
    map_zero]
  refine (sum_congr rfl fun i _ ↦ ?_).trans (hf (-n))
  split_ifs <;> simp

end Semiring

section Ring

variable {R : Type*} [Ring R]

@[simp]
theorem negSeries_neg (f : ℤ → R) : negSeries (-f) = -negSeries f := by
  ext n
  cases n <;> simp

@[simp]
theorem negSeries_sub (f g : ℤ → R) : negSeries (f - g) = negSeries f - negSeries g := by
  ext n
  cases n <;> simp

/-- **Popoviciu's reciprocity**, with denominators cleared. Let `Q` be a polynomial of degree at
most `d` and let `f` be a function on `ℤ` with `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for every integer
`n`. If `Q * ∑_{n ≥ 0} f(n) Xⁿ` is the polynomial `P`, then the product of the reflection
`x ^ d Q(1/x)` and `∑_{n ≥ 1} f(-n) Xⁿ` is the negative of the reflection `x ^ d P(1/x)`. -/
theorem coe_reflect_mul_negSeries {Q P : R[X]} {d : ℕ} {f : ℤ → R} (hQ : Q.natDegree ≤ d)
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0)
    (hP : (Q : R⟦X⟧) * mk (fun n : ℕ ↦ f n) = P) :
    (Q.reflect d : R⟦X⟧) * negSeries f = -(P.reflect d : R⟦X⟧) :=
  eq_neg_of_add_eq_zero_left (coe_reflect_mul_negSeries_add_coe_reflect hQ hf hP)

/-- Popoviciu's reciprocity, with denominators cleared and the numerators provided. Let `Q` be a
polynomial of degree at most `d` and let `f` be a function on `ℤ` with
`∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for every integer `n`. Then there is a polynomial `P` of degree less
than `d` with `Q * ∑_{n ≥ 0} f(n) Xⁿ = P`, and the product of the reflection `x ^ d Q(1/x)` and
`∑_{n ≥ 1} f(-n) Xⁿ` is the negative of the reflection `x ^ d P(1/x)`. -/
theorem exists_coe_mul_mk_eq_and_coe_reflect_mul_negSeries_eq {Q : R[X]} {d : ℕ} {f : ℤ → R}
    (hQ : Q.natDegree ≤ d)
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0) :
    ∃ P : R[X], P.degree < d ∧ (Q : R⟦X⟧) * mk (fun n : ℕ ↦ f n) = P ∧
      (Q.reflect d : R⟦X⟧) * negSeries f = -(P.reflect d : R⟦X⟧) := by
  obtain ⟨P, hPd, hP⟩ :=
    (exists_coe_mul_mk_eq_iff hQ (f ·)).2 (sum_coeff_mul_natCast_eq_zero fun n ↦ hf n)
  exact ⟨P, hPd, hP, coe_reflect_mul_negSeries hQ hf hP⟩

/-- **Reciprocity for vanishing differences**. Let `f` be a function on `ℤ` whose forward difference
of order `k` with step `N` vanishes. If `(1 - X ^ N) ^ k * ∑_{n ≥ 0} f(n) Xⁿ` is the polynomial `P`,
then `(1 - X ^ N) ^ k * ∑_{n ≥ 1} f(-n) Xⁿ` is `(-1) ^ (k + 1)` times the reflection
`x ^ (N * k) P(1/x)`. -/
theorem one_sub_X_pow_pow_mul_negSeries {N k : ℕ} {f : ℤ → R} (hf : Δ_[(N : ℤ)]^[k] f = 0)
    {P : R[X]} (hP : (1 - X ^ N : R⟦X⟧) ^ k * mk (fun n : ℕ ↦ f n) = P) :
    (1 - X ^ N : R⟦X⟧) ^ k * negSeries f = (-1) ^ (k + 1) * (P.reflect (N * k) : R⟦X⟧) := by
  have hreflect : (((1 - Polynomial.X ^ N : R[X]) ^ k).reflect (N * k) : R⟦X⟧) =
      (-1) ^ k * (1 - X ^ N) ^ k := by
    rw [Polynomial.reflect_one_sub_X_pow_pow, ← neg_sub, neg_pow, Polynomial.coe_mul,
      Polynomial.coe_one_sub_X_pow_pow]
    simp [← Polynomial.coeToPowerSeries.ringHom_apply]
  have key := coe_reflect_mul_negSeries (Q := (1 - Polynomial.X ^ N) ^ k) (P := P) (f := f)
    (d := N * k) (Polynomial.natDegree_one_sub_X_pow_pow_le N k)
    (fun n ↦ by rw [sum_coeff_one_sub_X_pow_pow_mul_eq_fwdDiff_iter_int, hf, Pi.zero_apply])
    (by rw [Polynomial.coe_one_sub_X_pow_pow, hP])
  rw [hreflect] at key
  obtain h | h := neg_one_pow_eq_or R⟦X⟧ k <;> simpa [pow_succ (-1 : R⟦X⟧), h] using key

/-- **Reciprocity for vanishing differences** with step `1`. Let `f` be a function on `ℤ` whose
forward difference of order `p + 1` vanishes. If `(1 - X) ^ (p + 1) * ∑_{n ≥ 0} f(n) Xⁿ` is the
polynomial `P`, then `(1 - X) ^ (p + 1) * ∑_{n ≥ 1} f(-n) Xⁿ` is `(-1) ^ p * X` times the reflection
`x ^ p P(1/x)`. -/
theorem one_sub_X_pow_mul_negSeries {p : ℕ} {f : ℤ → R} (hf : Δ_[1]^[p + 1] f = 0) {P : R[X]}
    (hP : (1 - X : R⟦X⟧) ^ (p + 1) * mk (fun n : ℕ ↦ f n) = P) :
    (1 - X : R⟦X⟧) ^ (p + 1) * negSeries f = (-1) ^ p * X * (P.reflect p : R⟦X⟧) := by
  have hPp : P.natDegree ≤ p := (natDegree_le_iff_of_one_sub_X_pow_mul_mk_eq hP).2 fun n ↦ by
    simpa [hf] using fwdDiff_iter_comp_natCast f 1 (p + 1) n
  have key := one_sub_X_pow_pow_mul_negSeries (N := 1) (k := p + 1) (by simpa using hf)
    (by rwa [pow_one])
  have hreflect : (P.reflect (p + 1) : R⟦X⟧) = X * (P.reflect p : R⟦X⟧) := by
    rw [Polynomial.reflect_add_eq_mul_X_pow hPp, pow_one, Polynomial.coe_mul, Polynomial.coe_X,
      X_mul]
  simpa [hreflect, pow_succ, mul_assoc] using key

/-- **Polynomial reciprocity**. Let `f` be a polynomial of degree at most `p`. If
`(1 - X) ^ (p + 1) * ∑_{n ≥ 0} f(n) Xⁿ` is the polynomial `P`, then
`(1 - X) ^ (p + 1) * ∑_{n ≥ 1} f(-n) Xⁿ` is `(-1) ^ p * X` times the reflection
`x ^ p P(1/x)`. -/
theorem one_sub_X_pow_mul_negSeries_eval {p : ℕ} {f P : R[X]} (hf : f.natDegree ≤ p)
    (hP : (1 - X : R⟦X⟧) ^ (p + 1) * mk (fun n : ℕ ↦ f.eval (n : R)) = P) :
    (1 - X : R⟦X⟧) ^ (p + 1) * negSeries (fun n : ℤ ↦ f.eval (n : R)) =
      (-1) ^ p * X * (P.reflect p : R⟦X⟧) :=
  one_sub_X_pow_mul_negSeries
    (Polynomial.fwdDiff_iter_eval_intCast_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hf))
    (by simpa using hP)

end Ring

end TauCeti
