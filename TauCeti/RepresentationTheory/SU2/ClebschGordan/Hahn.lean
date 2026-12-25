/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hahn.Basic
public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Data.Nat.Choose.Vandermonde
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Clebsch–Gordan coefficients are Hahn polynomials

Fix the spins `j₁ = N/2` and `j₂ = (N + a + b)/2` and the total magnetic quantum number
`m = (a - b)/2`, for natural numbers `N`, `a`, `b`. The admissible coupled spins are
`j = n + (a + b)/2` for `n = 0, …, N`, and the magnetic quantum number of the first spin is
`m₁ = N/2 - x` for `x = 0, …, N`. Read as a function of `x`, the Clebsch–Gordan coefficient
`(j₁ m₁ j₂ m₂ | j₁ j₂ j m)` is the square root of an explicit weight times the Hahn polynomial
`Q_n(x; a, b, N)` of DLMF 18.20.5 (`TauCeti.hahn`) [VK, §8.5.1, (1)–(3)]; [KV, §2.2]. Through
this identity, the orthogonality of the Clebsch–Gordan coefficients in the coupled indices
corresponds to the orthogonality of the Hahn polynomials at integral parameters.

## Main results

* `TauCeti.SU2.clebschGordan_eq_hahn`: with `j₁ = N/2`, `j₂ = (N + a + b)/2`, `j = n + (a + b)/2`,
  `m₁ = N/2 - x` and `m = (a - b)/2`, the coefficient `(j₁ m₁ j₂ m₂ | j m)` is
  `(-1)^x N!/a!` times
  `√((2n + a + b + 1)(a + x)! (N + b - x)! (n + a)! (n + a + b)!
    / (x! (N - x)! (n + b)! (N - n)! (N + n + a + b + 1)! n!))` times `Q_n(x; a, b, N)`.

## Implementation notes

Racah's sum [Edmonds, (3.6.11)] for these coefficients, after the factorials are grouped into
binomial coefficients, is `∑_z (-1)^z C(N - n, z) C(n, x - z) C(n + a + b, x + a - z)` up to the
factor `(N - n)! n! (n + a + b)!`. The Hahn polynomial, with its rising factorials written as
binomial coefficients and factorials, is
`∑_k (-1)^k C(n, k) C(N - k, x - k) C(n + a + b + k, a + k)` up to an explicit factor. The two
alternating sums agree up to the sign `(-1)^x` by
`Nat.sum_range_neg_one_pow_mul_choose_mul_choose_mul_choose`, which rests on Vandermonde's
identity. The remaining factors are matched by the factor under the square root of Racah's formula
(`TauCeti.SU2.clebschGordanPrefactor`).

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, (3.6.11), p. 45.
* [VK] N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §8.5.1, (1)–(3), pp. 546–547.
* [KV] A. U. Klimyk, N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  A. A. Kirillov (ed.), *Representation Theory and Noncommutative Harmonic Analysis II*,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, §2.2, p. 243.
* NIST Digital Library of Mathematical Functions, 18.20.5, <https://dlmf.nist.gov/18.20>.

The name and the form of the statement of `TauCeti.SU2.clebschGordan_eq_hahn` follow the prior
formalization lean-SFVK of B. J. Braams (<https://github.com/bjbraams/lean-SFVK>, Apache-2.0),
commit `2a512fe`, where it is stated without proof.
-/

public section

noncomputable section

namespace TauCeti.SU2

open Finset Polynomial

/-- The summand of Racah's sum for the coefficients of `TauCeti.SU2.clebschGordan_eq_hahn`, at an
index `z ≤ min(N - n, x)`, written with binomial coefficients. -/
private theorem clebschGordanTerm_eq_choose {N n a b x z : ℕ} (hn : n ≤ N) (hx : x ≤ N)
    (hzx : z ≤ x) (hzN : z ≤ N - n) :
    clebschGordanTerm N (N + a + b) (2 * n + a + b) (N - x) (x + a) z =
      (-1) ^ z * (N - n).choose z * n.choose (x - z) * (n + a + b).choose (x + a - z) /
        ((N - n).factorial * n.factorial * (n + a + b).factorial) := by
  rcases le_or_gt x (z + n) with hxz | hxz
  · rw [clebschGordanTerm_eq (a := N - n - z) (b := x - z) (c := x + a - z) (e := z + n - x)
      (f := z + n + b - x) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      Nat.cast_choose ℝ hzN, Nat.cast_choose ℝ (show x - z ≤ n by omega),
      Nat.cast_choose ℝ (show x + a - z ≤ n + a + b by omega),
      show n - (x - z) = z + n - x by omega, show n + a + b - (x + a - z) = z + n + b - x by omega]
    push_cast
    field_simp
  · rw [clebschGordanTerm_eq_zero (by omega), Nat.choose_eq_zero_of_lt (show n < x - z by omega)]
    simp

/-- Racah's sum for the coefficients of `TauCeti.SU2.clebschGordan_eq_hahn` is `(-1)^x` times the
binomial form of the Hahn polynomial. -/
private theorem sum_clebschGordanTerm_eq {N n a b x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    ∑ z ∈ range ((N + (N + a + b) - (2 * n + a + b)) / 2 + 1),
        clebschGordanTerm N (N + a + b) (2 * n + a + b) (N - x) (x + a) z =
      (-1) ^ x * ((∑ k ∈ range (x + 1), (-1) ^ k * n.choose k * (N - n + n - k).choose (x - k) *
          (n + a + b + k).choose (a + k) : ℝ) /
        ((N - n).factorial * n.factorial * (n + a + b).factorial)) := by
  -- the summands vanish for `z > x` on the left and for `z > N - n` on the right
  rw [show (N + (N + a + b) - (2 * n + a + b)) / 2 = N - n by omega, mul_div_assoc', ←
    Nat.sum_range_neg_one_pow_mul_choose_mul_choose_mul_choose, sum_div,
    ← sum_subset (range_subset_range.2 (Nat.succ_le_succ (min_le_left (N - n) x))),
    ← sum_subset (range_subset_range.2 (Nat.succ_le_succ (min_le_right (N - n) x)))]
  · refine sum_congr rfl fun z hz ↦ ?_
    have hz : z ≤ min (N - n) x := Nat.lt_succ_iff.1 (mem_range.1 hz)
    exact clebschGordanTerm_eq_choose hn hx (hz.trans (min_le_right _ _))
      (hz.trans (min_le_left _ _))
  · intro z hz hz'
    simp only [mem_range, not_lt] at hz hz'
    rw [Nat.choose_eq_zero_of_lt (show N - n < z by omega)]
    simp
  · intro z hz hz'
    simp only [mem_range, not_lt] at hz hz'
    exact clebschGordanTerm_eq_zero (by omega)

/-- A term of the Hahn polynomial `Q_n(x; a, b, N)`, times the factor of
`TauCeti.SU2.clebschGordan_eq_hahn`, written with binomial coefficients. -/
private theorem mul_hahn_term_eq_choose {N n a b x k : ℕ} (hn : n ≤ N) (hx : x ≤ N)
    (hkx : k ≤ x) :
    (N.factorial : ℝ) / (a.factorial * x.factorial * (N - x).factorial * (n + b).factorial *
        (N - n).factorial * n.factorial) *
      ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (n + (a : ℝ) + b + 1) *
          (ascPochhammer ℝ k).eval (-(x : ℝ)) /
        ((ascPochhammer ℝ k).eval ((a : ℝ) + 1) * (ascPochhammer ℝ k).eval (-(N : ℝ)) *
          k.factorial)) =
      (-1) ^ k * n.choose k * (N - n + n - k).choose (x - k) * (n + a + b + k).choose (a + k) /
        ((N - n).factorial * n.factorial * (n + a + b).factorial) := by
  -- the rising factorial `(m + 1)ₖ` is `(m + k)! / m!`
  have hasc (m : ℕ) :
      (ascPochhammer ℝ k).eval ((m : ℝ) + 1) = ((m + k).factorial : ℝ) / m.factorial := by
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by norm_cast,
      ascPochhammer_nat_eq_natCast_ascFactorial, eq_div_iff (by positivity), mul_comm,
      ← Nat.cast_mul, Nat.factorial_mul_ascFactorial]
  rcases lt_or_ge n k with hnk | hkn
  · rw [ascPochhammer_eval_neg_natCast (n := n), Nat.choose_eq_zero_of_lt hnk]
    simp
  rw [show (n : ℝ) + a + b + 1 = ((n + a + b : ℕ) : ℝ) + 1 by norm_cast, hasc, hasc,
    ascPochhammer_eval_neg_natCast, ascPochhammer_eval_neg_natCast,
    ascPochhammer_eval_neg_natCast, Nat.sub_add_cancel hn,
    Nat.cast_choose ℝ hkn, Nat.cast_choose ℝ hkx, Nat.cast_choose ℝ (hkn.trans hn),
    Nat.cast_choose ℝ (show x - k ≤ N - k by omega),
    Nat.cast_choose ℝ (show a + k ≤ n + a + b + k by omega),
    show N - k - (x - k) = N - x by omega, show n + a + b + k - (a + k) = n + b by omega]
  field_simp

/-- The Hahn polynomial `Q_n(x; a, b, N)`, times the factor of `TauCeti.SU2.clebschGordan_eq_hahn`,
written with binomial coefficients. -/
private theorem mul_hahn_eq_sum_choose {N n a b x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    (N.factorial : ℝ) / (a.factorial * x.factorial * (N - x).factorial * (n + b).factorial *
        (N - n).factorial * n.factorial) * hahn N n a b x =
      (∑ k ∈ range (x + 1), (-1) ^ k * n.choose k * (N - n + n - k).choose (x - k) *
          (n + a + b + k).choose (a + k) : ℝ) /
        ((N - n).factorial * n.factorial * (n + a + b).factorial) := by
  -- the terms vanish for `k > x` on the left, where `(-x)ₖ = 0`, and for `k > n` on the right
  rw [hahn_eq_sum, mul_sum, sum_div,
    ← sum_subset (range_subset_range.2 (Nat.succ_le_succ (min_le_left n x))),
    ← sum_subset (range_subset_range.2 (Nat.succ_le_succ (min_le_right n x)))]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk : k ≤ min n x := Nat.lt_succ_iff.1 (mem_range.1 hk)
    exact mul_hahn_term_eq_choose hn hx (hk.trans (min_le_right _ _))
  · intro k hk hk'
    simp only [mem_range, not_lt] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (show n < k by omega)]
    simp
  · intro k hk hk'
    simp only [mem_range, not_lt] at hk hk'
    rw [ascPochhammer_eval_neg_natCast (n := x), Nat.choose_eq_zero_of_lt (show x < k by omega)]
    simp

/-- **Clebsch–Gordan coefficients are Hahn polynomials** [VK, §8.5.1, (1)–(3)]; [KV, §2.2]. With
`j₁ = N/2`, `j₂ = (N + a + b)/2`, `j = n + (a + b)/2`, `m₁ = N/2 - x` and `m = (a - b)/2`, so that
`m₂ = m - m₁`, the coefficient `(j₁ m₁ j₂ m₂ | j₁ j₂ j m)` is
`(-1)^x N!/a! √((2n + a + b + 1)(a + x)! (N + b - x)! (n + a)! (n + a + b)!
  / (x! (N - x)! (n + b)! (N - n)! (N + n + a + b + 1)! n!)) Q_n(x; a, b, N)`,
for all `n, x ≤ N`. In indices, `i₁ = N - x`, `i₂ = x + a` and `i = n + a`. -/
theorem clebschGordan_eq_hahn {N n x : ℕ} (a b : ℕ) (hn : n ≤ N) (hx : x ≤ N) :
    clebschGordan N (N + a + b) (2 * n + a + b) (N - x) (x + a) (n + a) =
      (-1) ^ x * (N.factorial / a.factorial : ℝ) *
        Real.sqrt ((((2 * n + a + b + 1) * (a + x).factorial * (N + b - x).factorial *
            (n + a).factorial * (n + a + b).factorial : ℕ) : ℝ) /
          ((x.factorial * (N - x).factorial * (n + b).factorial * (N - n).factorial *
            (N + n + a + b + 1).factorial * n.factorial : ℕ) : ℝ)) *
        hahn N n a b x := by
  have hT : IsTriad N (N + a + b) (2 * n + a + b) := isTriad_iff_mod_two.2 (by omega)
  -- the factor under the square root is that of Racah's formula, divided by a square
  have hP : clebschGordanPrefactor N (N + a + b) (2 * n + a + b) (N - x) (x + a) (n + a) =
      (((2 * n + a + b + 1) * (N - n).factorial * n.factorial * (n + a + b).factorial *
        (N - x).factorial * x.factorial * (x + a).factorial * (N + b - x).factorial *
        (n + a).factorial * (n + b).factorial : ℕ) : ℝ) / ((N + n + a + b + 1).factorial : ℕ) := by
    rw [clebschGordanPrefactor_eq (a := N - n) (b := n) (c := n + a + b) (s := N + n + a + b)
        (by omega) (by omega) (by omega) (by omega),
      show N - (N - x) = x by omega, show N + a + b - (x + a) = N + b - x by omega,
      show 2 * n + a + b - (n + a) = n + b by omega]
  have hR : ((((2 * n + a + b + 1) * (a + x).factorial * (N + b - x).factorial *
            (n + a).factorial * (n + a + b).factorial : ℕ) : ℝ) /
          ((x.factorial * (N - x).factorial * (n + b).factorial * (N - n).factorial *
            (N + n + a + b + 1).factorial * n.factorial : ℕ) : ℝ)) =
      clebschGordanPrefactor N (N + a + b) (2 * n + a + b) (N - x) (x + a) (n + a) /
        ((x.factorial * (N - x).factorial * (n + b).factorial * (N - n).factorial *
          n.factorial : ℕ) : ℝ) ^ 2 := by
    rw [hP, Nat.add_comm a x]
    push_cast
    field_simp
  rw [clebschGordan_of_isTriad hT (by omega) (by omega) (by omega) (by omega),
    sum_clebschGordanTerm_eq hn hx, ← mul_hahn_eq_sum_choose hn hx, hR,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  push_cast
  field_simp

end TauCeti.SU2
