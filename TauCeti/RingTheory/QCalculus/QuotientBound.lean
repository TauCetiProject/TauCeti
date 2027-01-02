/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import TauCeti.RingTheory.QCalculus.FormalProduct
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# A bound for the coefficients of a quotient of infinite products

Let `q ≥ 1` be an element of an ordered commutative ring `R`, and let

`F = ∏_{j ≥ 1} (1 - X ^ j) / (1 - q X ^ j) ∈ R⟦X⟧`.

This file proves that the coefficient of `X ^ n` in `F` is at most `q ^ n`. For `q` the number of
elements of a finite field, this coefficient is the number of conjugacy classes of `GL_n` over the
field.

The bound cannot be read off from the factors one at a time: `F` has the factor `(1 - q X)⁻¹`, whose
coefficients are the `q ^ n`, but the coefficient of `X ^ n` in `(1 - q X) F` can have either sign.

## Main results

* `TauCeti.coeff_le_pow_of_mul_formalQPochhammerTail_eq`: the bound.

## Proof

Let `K₀ = (1 - X) / (1 - q X)` and `(1 - X ^ (m + 1)) Kₘ₊₁ = (q - X ^ m) Kₘ`. The sums
`S(w) = ∑ₘ Kₘ w ^ m` satisfy the functional equation `(1 - q w) S(w) = (1 - w) S(w X)` of the
q-binomial theorem. Iterating it from `w = X ^ 2` gives `F = S(X ^ 2) = ∑ₘ X ^ (2 m) Kₘ`. The
recursion for `Kₘ` bounds the coefficient of `X ^ r` in `Kₘ` by `(q - 1) q ^ (m - 1 + r)` for
`m ≥ 1`, and the bound for `F` is then the sum of a geometric progression.

The q-binomial theorem `TauCeti.hasSum_qPochhammer_mul_pow_mul_invOfUnit_qPochhammer` with
parameters `a = q⁻¹` and `b = q` expands `F` as well, but it needs `q` to be invertible in `R`, and
its argument is `w = X`, for which the terms do not add up to the bound.

## References

* D. K. Maslen, D. N. Rockmore, *Separation of variables and the computation of Fourier transforms
  on finite groups, I*, J. Amer. Math. Soc. **10** (1997), 169–214, for the bound `q ^ n` on the
  number of conjugacy classes of `GL_n(𝔽_q)`.
* G. Gasper, M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and
  its Applications 96, Cambridge University Press, 2004, (1.3.2) and its proof, for the functional
  equation.
-/

public section

open Finset PowerSeries

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The series `Kₘ` with `K₀ = (1 - X) / (1 - q X)` and
`(1 - X ^ (m + 1)) Kₘ₊₁ = (q - X ^ m) Kₘ`. -/
private noncomputable def quotientTerm (q : R) : ℕ → R⟦X⟧
  | 0 => (1 - X) * mk (q ^ ·)
  | m + 1 => (C q - X ^ m) * quotientTerm q m * invOfUnit (1 - X ^ (m + 1)) 1

private theorem one_sub_mul_quotientTerm_succ (q : R) (m : ℕ) :
    (1 - X ^ (m + 1)) * quotientTerm q (m + 1) = (C q - X ^ m) * quotientTerm q m := by
  rw [quotientTerm, mul_left_comm, mul_invOfUnit _ _ (by simp), mul_one]

private theorem one_sub_mul_quotientTerm_zero (q : R) :
    (1 - C q * X) * quotientTerm q 0 = 1 - X := by
  rw [quotientTerm]
  linear_combination (1 - X) * powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one q

/-- The functional equation `(1 - q w) S(w) = (1 - w) S(w X)` for the partial sums of
`S(w) = ∑ₘ Kₘ w ^ m`, with its error term. -/
private theorem one_sub_mul_sum_quotientTerm (q : R) (w : R⟦X⟧) (N : ℕ) :
    (1 - C q * w) * ∑ m ∈ range N, w ^ m * quotientTerm q m =
      (1 - w) * ∑ m ∈ range N, (w * X) ^ m * quotientTerm q m -
        w ^ N * ((1 - X ^ N) * quotientTerm q N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, one_sub_mul_quotientTerm_succ]
    linear_combination ih

/-- The functional equation, iterated from `w = X ^ 2`. -/
private theorem jet_sum_quotientTerm_mul_prod (q : R) (N j : ℕ) :
    jet R N ((∑ m ∈ range N, (X ^ 2) ^ m * quotientTerm q m) *
        ∏ i ∈ range j, (1 - C q * X ^ (i + 2))) =
      jet R N ((∑ m ∈ range N, (X ^ (j + 2)) ^ m * quotientTerm q m) *
        ∏ i ∈ range j, (1 - X ^ (i + 2))) := by
  have hstep (k : ℕ) :
      jet R N (1 - X ^ (k + 2)) *
          jet R N (∑ m ∈ range N, (X ^ (k + 1 + 2)) ^ m * quotientTerm q m) =
        jet R N (1 - C q * X ^ (k + 2)) *
          jet R N (∑ m ∈ range N, (X ^ (k + 2)) ^ m * quotientTerm q m) := by
    have h := congrArg (jet R N) (one_sub_mul_sum_quotientTerm q (X ^ (k + 2)) N)
    have h0 : jet R N ((X ^ (k + 2)) ^ N * ((1 - X ^ N) * quotientTerm q N)) = 0 := by
      rw [map_mul, ← pow_mul, jet_X_pow_eq_zero_of_le (Nat.le_mul_of_pos_left N (by omega)),
        zero_mul]
    rw [map_sub, h0, sub_zero, ← pow_succ, map_mul, map_mul] at h
    exact h.symm
  have h := prod_range_mul_eq_prod_range_mul
    (a := fun k ↦ jet R N (1 - X ^ (k + 2))) (b := fun k ↦ jet R N (1 - C q * X ^ (k + 2)))
    (t := fun k ↦ jet R N (∑ m ∈ range N, (X ^ (k + 2)) ^ m * quotientTerm q m)) hstep 0 j
  simp only [zero_add, ← map_prod, ← map_mul] at h
  rw [mul_comm, ← h, mul_comm]

/-- The expansion `F = ∑ₘ X ^ (2 m) Kₘ`, up to order `N`. -/
private theorem jet_eq_jet_sum_quotientTerm {F : R⟦X⟧} {q : R}
    (hF : F * formalQPochhammerTail q = formalQPochhammerTail 1) (N : ℕ) :
    jet R N F = jet R N (∑ m ∈ range N, (X ^ 2) ^ m * quotientTerm q m) := by
  have htail (a : R) : jet R N (formalQPochhammerTail a) =
      jet R N ((1 - C a * X) * ∏ i ∈ range N, (1 - C a * X ^ (i + 2))) := by
    refine jet_eq_jet_iff.2 fun d hd ↦ ?_
    rw [coeff_formalQPochhammerTail_of_le a (hd.le.trans N.le_succ), qPochhammer_def,
      prod_range_succ', mul_comm]
    congr 2
    · simp
    · exact prod_congr rfl fun i _ ↦ by ring
  -- Modulo `X ^ N` only the term `m = 0` of `S(X ^ (N + 2))` survives.
  have hlast : jet R N (∑ m ∈ range N, (X ^ (N + 2)) ^ m * quotientTerm q m) =
      jet R N (quotientTerm q 0) := by
    cases N with
    | zero => exact jet_eq_jet_iff.2 fun d hd ↦ (Nat.not_lt_zero d hd).elim
    | succ N =>
      rw [sum_range_succ', map_add, map_sum, sum_eq_zero fun m _ ↦ ?_]
      · simp
      · rw [map_mul, ← pow_mul, jet_X_pow_eq_zero_of_le (by nlinarith), zero_mul]
  have hu : IsUnit (jet R N (formalQPochhammerTail q)) :=
    (isUnit_formalQPochhammerTail q).map _
  refine hu.mul_right_cancel ?_
  have hsum := jet_sum_quotientTerm_mul_prod q N N
  have hzero := congrArg (jet R N) (one_sub_mul_quotientTerm_zero q)
  rw [← map_mul, hF, htail, htail]
  simp only [map_mul, hlast, map_one, one_mul] at hsum hzero ⊢
  linear_combination -jet R N (1 - C q * X) * hsum -
    jet R N (∏ i ∈ range N, (1 - X ^ (i + 2))) * hzero

section Order

variable [PartialOrder R] [IsOrderedRing R] {q : R}

/-- If the first coefficients of `Kₘ₊₁` satisfy the bound, so does the next one of
`X ^ (m + 1) Kₘ₊₁`. -/
private theorem coeff_X_pow_mul_quotientTerm_le (hq : 1 ≤ q) {m r : ℕ}
    (h : ∀ s ≤ r, coeff s (quotientTerm q (m + 1)) ≤ (q - 1) * q ^ (m + s)) :
    coeff (r + 1) (X ^ (m + 1) * quotientTerm q (m + 1)) ≤ (q - 1) * q ^ r := by
  rw [coeff_X_pow_mul']
  split_ifs with hm
  · simpa [Nat.add_sub_cancel' (Nat.le_of_succ_le_succ hm)] using h (r - m) (Nat.sub_le r m)
  · exact mul_nonneg (sub_nonneg.2 hq) (pow_nonneg (zero_le_one.trans hq) r)

/-- A bound for the coefficients of `(1 - X ^ (m + 1)) Kₘ₊₁` gives one for those of `Kₘ₊₁`. -/
private theorem coeff_quotientTerm_le_of_one_sub_mul (hq : 1 ≤ q) {m : ℕ}
    (h0 : coeff 0 ((1 - X ^ (m + 1)) * quotientTerm q (m + 1)) ≤ (q - 1) * q ^ m)
    (h : ∀ r, coeff (r + 1) ((1 - X ^ (m + 1)) * quotientTerm q (m + 1)) + (q - 1) * q ^ r ≤
      (q - 1) * q ^ (m + r + 1)) (r : ℕ) :
    coeff r (quotientTerm q (m + 1)) ≤ (q - 1) * q ^ (m + r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simpa [sub_mul] using h0
    | succ r =>
      refine le_trans ?_ (h r)
      rw [one_sub_mul, map_sub, sub_add_eq_add_sub, le_sub_iff_add_le]
      exact add_le_add_right
        (coeff_X_pow_mul_quotientTerm_le hq fun s hs ↦ ih s (Nat.lt_succ_of_le hs)) _

/-- The bounds for the coefficients of `(1 - X ^ (m + 1)) Kₘ₊₁`. -/
private theorem coeff_one_sub_mul_quotientTerm_le (hq : 1 ≤ q) (m : ℕ) :
    coeff 0 ((1 - X ^ (m + 1)) * quotientTerm q (m + 1)) ≤ (q - 1) * q ^ m ∧
      ∀ r, coeff (r + 1) ((1 - X ^ (m + 1)) * quotientTerm q (m + 1)) + (q - 1) * q ^ r ≤
        (q - 1) * q ^ (m + r + 1) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  induction m with
  | zero =>
    have h : (1 - X ^ (0 + 1)) * quotientTerm q (0 + 1) = C (q - 1) * quotientTerm q 0 := by
      rw [one_sub_mul_quotientTerm_succ, pow_zero, map_sub, map_one]
    rw [h]
    refine ⟨by simp [quotientTerm], fun r ↦ le_of_eq ?_⟩
    rw [coeff_C_mul, quotientTerm, one_sub_mul, map_sub, coeff_succ_X_mul, coeff_mk, coeff_mk]
    ring
  | succ m ih =>
    have h : (1 - X ^ (m + 1 + 1)) * quotientTerm q (m + 1 + 1) =
        C q * ((1 - X ^ (m + 1)) * quotientTerm q (m + 1)) +
          C (q - 1) * (X ^ (m + 1) * quotientTerm q (m + 1)) := by
      rw [one_sub_mul_quotientTerm_succ, map_sub, map_one]
      ring
    have hK := coeff_quotientTerm_le_of_one_sub_mul hq ih.1 ih.2
    simp only [h, map_add, coeff_C_mul]
    refine ⟨?_, fun r ↦ ?_⟩
    · calc _ = q * coeff 0 ((1 - X ^ (m + 1)) * quotientTerm q (m + 1)) := by simp
        _ ≤ q * ((q - 1) * q ^ m) := mul_le_mul_of_nonneg_left ih.1 hq0
        _ = (q - 1) * q ^ (m + 1) := by ring
    · have hX := mul_le_mul_of_nonneg_left
        (coeff_X_pow_mul_quotientTerm_le (r := r) hq fun s _ ↦ hK s) (sub_nonneg.2 hq)
      calc _ ≤ q * coeff (r + 1) ((1 - X ^ (m + 1)) * quotientTerm q (m + 1)) +
            (q - 1) * ((q - 1) * q ^ r) + (q - 1) * q ^ r := by gcongr
        _ = q * (coeff (r + 1) ((1 - X ^ (m + 1)) * quotientTerm q (m + 1)) +
            (q - 1) * q ^ r) := by ring
        _ ≤ q * ((q - 1) * q ^ (m + r + 1)) := mul_le_mul_of_nonneg_left (ih.2 r) hq0
        _ = (q - 1) * q ^ (m + 1 + r + 1) := by ring

/-- **The coefficients of `∏_{j ≥ 1} (1 - X ^ j) / (1 - q X ^ j)` are at most the powers of `q`**,
for `q ≥ 1` in an ordered commutative ring. -/
theorem coeff_le_pow_of_mul_formalQPochhammerTail_eq {F : R⟦X⟧} (hq : 1 ≤ q)
    (hF : F * formalQPochhammerTail q = formalQPochhammerTail 1) (n : ℕ) :
    coeff n F ≤ q ^ n := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hK (m r : ℕ) : coeff r (quotientTerm q (m + 1)) ≤ (q - 1) * q ^ (m + r) :=
    have h := coeff_one_sub_mul_quotientTerm_le hq m
    coeff_quotientTerm_le_of_one_sub_mul hq h.1 h.2 r
  rw [jet_eq_jet_iff.1 (jet_eq_jet_sum_quotientTerm hF (n + 1)) n n.lt_succ_self, map_sum]
  cases n with
  | zero => simp [quotientTerm]
  | succ n =>
    have h0 : coeff (n + 1) ((X ^ 2) ^ 0 * quotientTerm q 0) = q ^ (n + 1) - q ^ n := by
      rw [pow_zero, one_mul, quotientTerm, one_sub_mul, map_sub, coeff_succ_X_mul, coeff_mk,
        coeff_mk]
    have hlast : coeff (n + 1) ((X ^ 2) ^ (n + 1) * quotientTerm q (n + 1)) = 0 := by
      rw [← pow_mul, coeff_X_pow_mul', ite_eq_right (by omega)]
    have hterm (m : ℕ) : coeff (n + 1) ((X ^ 2) ^ (m + 1) * quotientTerm q (m + 1)) ≤
        (q - 1) * q ^ (n - 1 - m) := by
      rw [← pow_mul, coeff_X_pow_mul']
      split_ifs with h
      · refine (hK m _).trans_eq ?_
        congr 2
        omega
      · exact mul_nonneg (sub_nonneg.2 hq) (pow_nonneg hq0 _)
    rw [sum_range_succ', h0, sum_range_succ, hlast, add_zero]
    calc _ ≤ ∑ m ∈ range n, (q - 1) * q ^ (n - 1 - m) + (q ^ (n + 1) - q ^ n) := by
          gcongr with m
          exact hterm m
      _ = q ^ (n + 1) - 1 := by
          rw [sum_range_reflect (fun m ↦ (q - 1) * q ^ m), ← mul_sum, mul_geom_sum]
          ring
      _ ≤ q ^ (n + 1) := sub_le_self _ zero_le_one

end Order

end TauCeti
