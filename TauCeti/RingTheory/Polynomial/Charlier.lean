/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Charlier polynomials

For `a` in a division ring `K` and `n : ℕ`, the Charlier polynomial `Polynomial.charlier a n` is

  `cₙ(x; a) = ∑_{j ≤ n} C(n, j) (-a⁻¹)ʲ x (x - 1) ⋯ (x - j + 1)`,

the terminating `₂F₀(-n, -x; ; -1/a)` of DLMF 18.20.8, written with Mathlib's falling factorial
`descPochhammer K j`. At `a = 0` every Charlier polynomial is the junk value `1`.

At natural arguments `cₙ(x; a) = ∑_j C(n, j) C(x, j) j! (-a⁻¹)ʲ`, which is symmetric in `n` and
`x`, and which matches a generalized Laguerre polynomial with parameter `x - n`.

## Main results

* `Polynomial.charlier`: the Charlier polynomial, with `charlier_def`, `charlier_zero_right`,
  `charlier_zero_left`, `charlier_one` and `eval_zero_charlier`.
* `Polynomial.coeff_charlier_self`, `Polynomial.natDegree_charlier`,
  `Polynomial.degree_charlier`, `Polynomial.leadingCoeff_charlier`: for `a ≠ 0`, `cₙ(x; a)` has
  degree `n` and leading coefficient `(-a⁻¹)ⁿ`; `Polynomial.map_charlier`: compatibility with ring
  homomorphisms.
* `Polynomial.eval_charlier_natCast`: the value at a natural number `x`, and
  `Polynomial.commute_eval_charlier_natCast`: this value commutes with `a`.
* `Polynomial.charlier_symm`: duality, `cₙ(x; a) = cₓ(n; a)` for natural `n` and `x`.
* `Polynomial.charlier_eq_laguerre`: `cₙ(x; a) = (-1)ⁿ n! a⁻ⁿ Lₙ^{(x - n)}(a)` for `a ≠ 0` and
  natural `x`, over a field of characteristic zero.
* `Polynomial.charlier_succ_eval_add_one`: the forward difference in the argument,
  `cₙ₊₁(x + 1; a) - cₙ₊₁(x; a) = -a⁻¹ (n + 1) cₙ(x; a)`.
* `Polynomial.charlier_succ_eval_natCast_succ`: the dual recurrence in the degree,
  `cₙ₊₁(x + 1; a) = cₙ(x + 1; a) - a⁻¹ (x + 1) cₙ(x; a)` for natural `x`.

## References

* NIST *Digital Library of Mathematical Functions*, 18.20.8, <https://dlmf.nist.gov/18.20>.
* A. U. Klimyk and N. Ya. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  A. A. Kirillov (ed.), *Representation Theory and Noncommutative Harmonic Analysis II*,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, Part II, Chapter 6, §1.4 (5)–(7),
  p. 239.
-/

public section

open Finset
open scoped Nat

namespace Polynomial

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The Charlier polynomial `cₙ(x; a) = ∑_{j ≤ n} C(n, j) (-a⁻¹)ʲ x (x - 1) ⋯ (x - j + 1)`, the
terminating `₂F₀(-n, -x; ; -1/a)` of DLMF 18.20.8. At `a = 0` it is the junk value `1`. -/
noncomputable def charlier (a : K) (n : ℕ) : K[X] :=
  ∑ j ∈ range (n + 1), C ((n.choose j : K) * (-a⁻¹) ^ j) * descPochhammer K j

/-- The defining sum of `Polynomial.charlier`. -/
theorem charlier_def (a : K) (n : ℕ) :
    charlier a n = ∑ j ∈ range (n + 1), C ((n.choose j : K) * (-a⁻¹) ^ j) * descPochhammer K j :=
  (rfl)

/-- The Charlier polynomial of degree `0` is `1`. -/
@[simp]
theorem charlier_zero_right (a : K) : charlier a 0 = 1 := by
  simp [charlier]

/-- At the parameter `a = 0` every Charlier polynomial is the junk value `1`. -/
@[simp]
theorem charlier_zero_left (n : ℕ) : charlier (0 : K) n = 1 := by
  rw [charlier, sum_range_succ']
  simp

/-- The Charlier polynomial of degree `1` is `1 - a⁻¹ X`. -/
@[simp]
theorem charlier_one (a : K) : charlier a 1 = 1 - C a⁻¹ * X := by
  simp [charlier, sum_range_succ, sub_eq_add_neg]

/-- The Charlier polynomial `cₙ(x; a)` has natural degree at most `n`. -/
theorem natDegree_charlier_le (a : K) (n : ℕ) : (charlier a n).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
  rw [TauCeti.descPochhammer_natDegree]
  exact Nat.lt_succ_iff.1 (mem_range.1 hj)

/-- The Charlier polynomial `cₙ(x; a)` has degree at most `n`. -/
theorem degree_charlier_le (a : K) (n : ℕ) : (charlier a n).degree ≤ n :=
  degree_le_of_natDegree_le (natDegree_charlier_le a n)

/-- The coefficients of `cₙ(x; a)` vanish above degree `n`. -/
@[simp]
theorem coeff_charlier_of_lt (a : K) {n k : ℕ} (h : n < k) : (charlier a n).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_charlier_le a n).trans_lt h)

/-- The coefficient of `Xⁿ` in `cₙ(x; a)` is `(-a⁻¹)ⁿ`; at the junk parameter `a = 0` it is
`0` for `n ≠ 0`. -/
@[simp]
theorem coeff_charlier_self (a : K) (n : ℕ) : (charlier a n).coeff n = (-a⁻¹) ^ n := by
  rw [charlier, sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul, Nat.choose_self,
    Nat.cast_one, one_mul]
  have h := (TauCeti.monic_descPochhammer (R := K) n).leadingCoeff
  rw [leadingCoeff, TauCeti.descPochhammer_natDegree] at h
  rw [h, mul_one, add_eq_right]
  refine sum_eq_zero fun j hj => ?_
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by
    rw [TauCeti.descPochhammer_natDegree]; exact mem_range.1 hj), mul_zero]

/-- For `a ≠ 0` the coefficient `(-a⁻¹)ⁿ` of `Xⁿ` in `cₙ(x; a)` is nonzero. -/
theorem coeff_charlier_self_ne_zero {a : K} (ha : a ≠ 0) (n : ℕ) :
    (charlier a n).coeff n ≠ 0 := by
  rw [coeff_charlier_self]
  exact pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero ha))

/-- For `a ≠ 0` the Charlier polynomial `cₙ(x; a)` has natural degree `n`. -/
@[simp]
theorem natDegree_charlier {a : K} (ha : a ≠ 0) (n : ℕ) : (charlier a n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_charlier_le a n) (coeff_charlier_self_ne_zero ha n)

/-- For `a ≠ 0` the Charlier polynomial `cₙ(x; a)` has degree `n`. -/
@[simp]
theorem degree_charlier {a : K} (ha : a ≠ 0) (n : ℕ) : (charlier a n).degree = n :=
  degree_eq_of_le_of_coeff_ne_zero (degree_charlier_le a n) (coeff_charlier_self_ne_zero ha n)

/-- For `a ≠ 0` the leading coefficient of `cₙ(x; a)` is `(-a⁻¹)ⁿ`. -/
@[simp]
theorem leadingCoeff_charlier {a : K} (ha : a ≠ 0) (n : ℕ) :
    (charlier a n).leadingCoeff = (-a⁻¹) ^ n := by
  rw [leadingCoeff, natDegree_charlier ha, coeff_charlier_self]

/-- A ring homomorphism `f` between division rings maps `cₙ(x; a)` to `cₙ(x; f a)`. -/
@[simp]
theorem map_charlier {L : Type*} [DivisionRing L] (f : K →+* L) (a : K) (n : ℕ) :
    (charlier a n).map f = charlier (f a) n := by
  simp [charlier, Polynomial.map_sum]

/-- Every Charlier polynomial takes the value `1` at the origin. -/
@[simp]
theorem eval_zero_charlier (a : K) (n : ℕ) : (charlier a n).eval 0 = 1 := by
  rw [charlier, sum_range_succ', eval_add, eval_finsetSum]
  simp only [eval_C_mul]
  simp [descPochhammer_ne_zero_eval_zero]

/-- The value of a Charlier polynomial at a natural number `x` is
`∑_{j ≤ n} C(n, j) C(x, j) j! (-a⁻¹)ʲ`. -/
theorem eval_charlier_natCast (a : K) (n x : ℕ) :
    (charlier a n).eval (x : K) =
      ∑ j ∈ range (n + 1), (n.choose j : K) * x.choose j * j ! * (-a⁻¹) ^ j := by
  simp only [charlier, eval_finsetSum, eval_C_mul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  -- the natural numbers are central
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← Nat.cast_comm, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    mul_comm j !, Nat.mul_assoc]

/-- At a natural number, the value of a Charlier polynomial commutes with the parameter `a`. -/
theorem commute_eval_charlier_natCast (a : K) (n x : ℕ) :
    Commute ((charlier a n).eval (x : K)) a := by
  rw [eval_charlier_natCast]
  exact Commute.sum_left _ _ _ fun j _ => (((Nat.cast_commute _ a).mul_left
    (Nat.cast_commute _ a)).mul_left (Nat.cast_commute _ a)).mul_left
    ((Commute.refl a).inv_left₀.neg_left.pow_left j)

/-- The sum of `eval_charlier_natCast` may be extended to any range containing `n`. -/
private theorem eval_charlier_natCast_eq_sum (a : K) {n N : ℕ} (h : n ≤ N) (x : ℕ) :
    (charlier a n).eval (x : K) =
      ∑ j ∈ range (N + 1), (n.choose j : K) * x.choose j * j ! * (-a⁻¹) ^ j := by
  rw [eval_charlier_natCast]
  refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_mul, zero_mul, zero_mul]

/-- **Duality of the Charlier polynomials**: `cₙ(x; a) = cₓ(n; a)` for natural `n` and `x`. -/
theorem charlier_symm (a : K) (n x : ℕ) :
    (charlier a n).eval (x : K) = (charlier a x).eval (n : K) := by
  rw [eval_charlier_natCast_eq_sum a (Nat.le_add_right n x),
    eval_charlier_natCast_eq_sum a (Nat.le_add_left x n)]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_comm (n.choose j)]

/-- **Forward difference of the Charlier polynomials** in the argument:
`cₙ₊₁(x + 1; a) = cₙ₊₁(x; a) - a⁻¹ (n + 1) cₙ(x; a)`. -/
theorem charlier_succ_eval_add_one (a x : K) (n : ℕ) :
    (charlier a (n + 1)).eval (x + 1) =
      (charlier a (n + 1)).eval x - a⁻¹ * (n + 1) * (charlier a n).eval x := by
  suffices h : (charlier a (n + 1)).eval (x + 1) - (charlier a (n + 1)).eval x =
      -a⁻¹ * ((n + 1 : ℕ) : K) * (charlier a n).eval x by
    rw [← sub_add_cancel ((charlier a (n + 1)).eval (x + 1)) ((charlier a (n + 1)).eval x), h,
      Nat.cast_succ, neg_mul, neg_mul]
    abel
  simp only [charlier, eval_finsetSum, eval_C_mul, mul_sum, ← sum_sub_distrib]
  rw [sum_range_succ' _ (n + 1)]
  simp only [descPochhammer_zero, eval_one, sub_self, add_zero]
  refine sum_congr rfl fun i _ => ?_
  have hD := congrFun (TauCeti.fwdDiff_descPochhammer_succ_eval (R := K) i) x
  simp only [fwdDiff] at hD
  -- move the central natural factors to the front as scalars
  rw [← mul_sub, hD, (Nat.cast_commute (n + 1) (-a⁻¹)).symm.eq]
  simp only [← nsmul_eq_mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ']
  rw [mul_comm (n.choose i), Nat.add_one_mul_choose_eq, mul_comm]

/-- **The dual recurrence in the degree**: for natural `x`,
`cₙ₊₁(x + 1; a) = cₙ(x + 1; a) - a⁻¹ (x + 1) cₙ(x; a)`. -/
theorem charlier_succ_eval_natCast_succ (a : K) (n x : ℕ) :
    (charlier a (n + 1)).eval ((x + 1 : ℕ) : K) =
      (charlier a n).eval ((x + 1 : ℕ) : K) - a⁻¹ * (x + 1) * (charlier a n).eval (x : K) := by
  rw [charlier_symm a (n + 1), charlier_symm a n (x + 1), charlier_symm a n x, Nat.cast_succ]
  exact charlier_succ_eval_add_one a n x

end DivisionRing

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- **Charlier and Laguerre**: for `a ≠ 0` and natural `x`, over a field of characteristic zero,
`cₙ(x; a) = (-1)ⁿ n! a⁻ⁿ Lₙ^{(x - n)}(a)`. -/
theorem charlier_eq_laguerre (a : K) (ha : a ≠ 0) (n x : ℕ) :
    (charlier a n).eval (x : K) =
      (-1) ^ n * n ! * (a ^ n)⁻¹ * (laguerre ((x : K) - n) n).eval a := by
  rw [eval_laguerre_natCast_sub, eval_charlier_natCast, mul_sum]
  symm
  rw [sum_subset (range_subset_range.2 (by omega : min x n + 1 ≤ n + 1)) fun s h hs => by
    rw [Nat.choose_eq_zero_of_lt (n := x) (by simp at h hs; omega)]; simp]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + s := ⟨n - s, by simp at hs; omega⟩
  have hc : ((m + s) ! : K) / m ! = (m + s).choose s * s ! := by
    rw [div_eq_iff (Nat.cast_ne_zero.2 m.factorial_ne_zero),
      ← Nat.add_choose_mul_factorial_mul_factorial]
    push_cast
    ring
  have hs : (-1 : K) ^ (m + s) * (-a) ^ m * (a ^ (m + s))⁻¹ = (-a⁻¹) ^ s := by
    rw [neg_pow a, neg_pow a⁻¹, pow_add, pow_add, inv_pow, mul_inv]
    field_simp
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [Nat.add_sub_cancel, ← hs]
  linear_combination (x.choose s * ((-1) ^ (m + s) * (-a) ^ m * (a ^ (m + s))⁻¹) : K) * hc

end Field

end Polynomial
