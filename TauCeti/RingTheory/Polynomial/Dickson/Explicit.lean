/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson

/-!
# The explicit formula for Dickson polynomials of the first kind

The Dickson polynomial of the first kind `D_n(x, a) = dickson 1 a n` has the explicit expansion
`D_n(x, a) = ∑_{i ≤ n / 2} n / (n - i) * C(n - i, i) * (-a) ^ i * x ^ (n - 2 i)` for `n ≠ 0`.
The coefficient `n / (n - i) * C(n - i, i)` is a natural number, `dicksonCoeff n i`. At `n = 0`
the formula fails over `ℤ`: `D_0 = 2`, while the sum is `dicksonCoeff 0 0 = 0`.

## Main definitions

* `TauCeti.dicksonCoeff n i`: the natural number `n * C(n - i, i) / (n - i)`.

## Main statements

* `TauCeti.sub_mul_dicksonCoeff`: `(n - i) * dicksonCoeff n i = n * C(n - i, i)`, so the
  quotient is exact.
* `TauCeti.dicksonCoeff_eq_choose_add_choose`: for `n = m + i + 2`,
  `dicksonCoeff n (i + 1) = C(m + 1, i + 1) + C(m, i)`.
* `TauCeti.dicksonCoeff_add_two_add_one`: the rule
  `dicksonCoeff (n + 2) (i + 1) = dicksonCoeff (n + 1) (i + 1) + dicksonCoeff n i`, for `n + i ≠ 0`.
* `TauCeti.dickson_one_eq_sum`: the explicit formula for `dickson 1 a n`, `n ≠ 0`, over every
  commutative ring.
* `TauCeti.dickson_one_one_comp_two_mul_X`: `D_n(2 x, 1) = 2 T_n(x)` for the Chebyshev
  polynomial `T_n` of the first kind, over every commutative ring.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press,
  2000, §1.4, Corollary 1, p. 24.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  (7.6) and (7.7), p. 355.
-/

public section

open Polynomial Finset

namespace TauCeti

/-! ### The coefficients -/

/-- The coefficient `n / (n - i) * C(n - i, i)` of `(-a) ^ i * X ^ (n - 2 * i)` in the Dickson
polynomial `dickson 1 a n`, as a quotient of natural numbers. The quotient is exact
(`sub_mul_dicksonCoeff`). -/
def dicksonCoeff (n i : ℕ) : ℕ :=
  n * (n - i).choose i / (n - i)

/-- The defining formula of `dicksonCoeff`. -/
theorem dicksonCoeff_def (n i : ℕ) : dicksonCoeff n i = n * (n - i).choose i / (n - i) :=
  (rfl)

/-- `dicksonCoeff 0 i = 0`: the sum of `dickson_one_eq_sum` is `0` at `n = 0`. -/
@[simp]
theorem dicksonCoeff_zero_left (i : ℕ) : dicksonCoeff 0 i = 0 := by
  rw [dicksonCoeff_def, zero_mul, Nat.zero_div]

/-- The leading coefficient: `dicksonCoeff n 0 = 1` for `n ≠ 0`. -/
@[simp]
theorem dicksonCoeff_zero_right {n : ℕ} (hn : n ≠ 0) : dicksonCoeff n 0 = 1 := by
  rw [dicksonCoeff_def, Nat.sub_zero, Nat.choose_zero_right, mul_one,
    Nat.div_self (Nat.pos_of_ne_zero hn)]

/-- `dicksonCoeff n i` vanishes for `n < 2 * i`, where `C(n - i, i) = 0`. -/
theorem dicksonCoeff_eq_zero_of_lt {n i : ℕ} (h : n < 2 * i) : dicksonCoeff n i = 0 := by
  rw [dicksonCoeff_def, Nat.choose_eq_zero_of_lt (by omega), mul_zero, Nat.zero_div]

/-- The closed form of `dicksonCoeff n (i + 1)` with two binomial coefficients, for
`n = m + i + 2`: `n / (n - i - 1) * C(n - i - 1, i + 1) = C(n - i - 1, i + 1) + C(n - i - 2, i)`. -/
theorem dicksonCoeff_eq_choose_add_choose (m i : ℕ) :
    dicksonCoeff (m + i + 2) (i + 1) = (m + 1).choose (i + 1) + m.choose i := by
  have hsub : m + i + 2 - (i + 1) = m + 1 := by omega
  rw [dicksonCoeff_def, hsub]
  refine Nat.div_eq_of_eq_mul_left m.succ_pos ?_
  linarith [Nat.add_one_mul_choose_eq m i]

/-- **Integrality of the Dickson coefficients**: `(n - i) * dicksonCoeff n i = n * C(n - i, i)`.
For `n < 2 * i` both sides are `0`. -/
theorem sub_mul_dicksonCoeff (n i : ℕ) :
    (n - i) * dicksonCoeff n i = n * (n - i).choose i := by
  rcases lt_or_ge n (2 * i) with h | h
  · rw [dicksonCoeff_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega), mul_zero, mul_zero]
  rcases i with _ | i
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + i + 2 := ⟨n - i - 2, by omega⟩
  have hsub : m + i + 2 - (i + 1) = m + 1 := by omega
  rw [dicksonCoeff_eq_choose_add_choose, hsub]
  linarith [Nat.add_one_mul_choose_eq m i]

/-- **Pascal's rule for the Dickson coefficients**:
`dicksonCoeff (n + 2) (i + 1) = dicksonCoeff (n + 1) (i + 1) + dicksonCoeff n i` for `n + i ≠ 0`.
At `n = i = 0` the left side is `2` and the right side is `0`. -/
theorem dicksonCoeff_add_two_add_one {n i : ℕ} (h : n + i ≠ 0) :
    dicksonCoeff (n + 2) (i + 1) = dicksonCoeff (n + 1) (i + 1) + dicksonCoeff n i := by
  rcases lt_or_ge n (2 * i) with hn | hn
  · rw [dicksonCoeff_eq_zero_of_lt hn, dicksonCoeff_eq_zero_of_lt (by omega),
      dicksonCoeff_eq_zero_of_lt (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + i + 1 := ⟨n - i - 1, by omega⟩
  have e₁ : m + i + 1 + 2 = m + 1 + i + 2 := by omega
  have e₂ : m + i + 1 + 1 = m + i + 2 := by omega
  rw [e₁, e₂, dicksonCoeff_eq_choose_add_choose, dicksonCoeff_eq_choose_add_choose,
    Nat.choose_succ_succ (m + 1) i]
  rcases i with _ | j
  · rw [dicksonCoeff_zero_right (by omega)]
    simp only [Nat.choose_zero_right]
    ring
  · have e₃ : m + (j + 1) + 1 = m + j + 2 := by omega
    rw [e₃, dicksonCoeff_eq_choose_add_choose, Nat.choose_succ_succ m j]
    ring

/-! ### The explicit formula -/

variable {R : Type*} [CommRing R]

/-- The term `dicksonCoeff n i * (-a) ^ i * X ^ (n - 2 * i)` of `dickson_one_eq_sum`. -/
private noncomputable def dicksonTerm (a : R) (n i : ℕ) : R[X] :=
  C ((dicksonCoeff n i : R) * (-a) ^ i) * X ^ (n - 2 * i)

/-- The term `dicksonTerm a n i` vanishes for `n < 2 * i`. -/
private theorem dicksonTerm_eq_zero (a : R) {n i : ℕ} (h : n < 2 * i) : dicksonTerm a n i = 0 := by
  rw [dicksonTerm, dicksonCoeff_eq_zero_of_lt h, Nat.cast_zero, zero_mul, map_zero, zero_mul]

/-- The leading term: `dicksonTerm a n 0 = X ^ n` for `n ≠ 0`. -/
private theorem dicksonTerm_zero_right (a : R) {n : ℕ} (hn : n ≠ 0) :
    dicksonTerm a n 0 = X ^ n := by
  rw [dicksonTerm, dicksonCoeff_zero_right hn, Nat.cast_one, pow_zero, mul_one, map_one, one_mul,
    Nat.mul_zero, Nat.sub_zero]

/-- The recurrence of the terms, from `dicksonCoeff_add_two_add_one`. -/
private theorem dicksonTerm_add_two (a : R) {n i : ℕ} (h : n + i ≠ 0) :
    dicksonTerm a (n + 2) (i + 1) =
      X * dicksonTerm a (n + 1) (i + 1) - C a * dicksonTerm a n i := by
  have hX : X * dicksonTerm a (n + 1) (i + 1) =
      C ((dicksonCoeff (n + 1) (i + 1) : R) * (-a) ^ (i + 1)) * X ^ (n - 2 * i) := by
    rcases lt_or_ge n (2 * i + 1) with hn | hn
    · -- the coefficient `dicksonCoeff (n + 1) (i + 1)` is `0`
      rw [dicksonTerm_eq_zero a (by omega), dicksonCoeff_eq_zero_of_lt (by omega), mul_zero,
        Nat.cast_zero, zero_mul, map_zero, zero_mul]
    · have e : n + 1 - 2 * (i + 1) + 1 = n - 2 * i := by omega
      rw [dicksonTerm, mul_left_comm, ← pow_succ', e]
  have e : n + 2 - 2 * (i + 1) = n - 2 * i := by omega
  rw [hX, dicksonTerm, dicksonTerm, e, dicksonCoeff_add_two_add_one h]
  simp only [Nat.cast_add, map_mul, map_add, map_pow, map_neg]
  ring

/-- The recurrence of the sums of terms, for `n ≠ 0`. -/
private theorem sum_dicksonTerm_add_two (a : R) {n : ℕ} (hn : n ≠ 0) :
    ∑ i ∈ range (n + 2 + 1), dicksonTerm a (n + 2) i =
      X * ∑ i ∈ range (n + 1 + 1), dicksonTerm a (n + 1) i -
        C a * ∑ i ∈ range (n + 1), dicksonTerm a n i := by
  -- the top term `i = n + 2` vanishes
  have htop : ∑ i ∈ range (n + 2 + 1), dicksonTerm a (n + 2) i =
      ∑ i ∈ range (n + 1), dicksonTerm a (n + 2) (i + 1) + dicksonTerm a (n + 2) 0 := by
    rw [sum_range_succ', sum_range_succ (fun i => dicksonTerm a (n + 2) (i + 1)) (n + 1),
      dicksonTerm_eq_zero a (by omega : n + 2 < 2 * (n + 1 + 1)), add_zero]
  have hrec : ∑ i ∈ range (n + 1), dicksonTerm a (n + 2) (i + 1) =
      X * ∑ i ∈ range (n + 1), dicksonTerm a (n + 1) (i + 1) -
        C a * ∑ i ∈ range (n + 1), dicksonTerm a n i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => dicksonTerm_add_two a (by omega)
  have h₀ : dicksonTerm a (n + 2) 0 = X * dicksonTerm a (n + 1) 0 := by
    rw [dicksonTerm_zero_right a (by omega), dicksonTerm_zero_right a (by omega), pow_succ']
  rw [htop, hrec, h₀, sum_range_succ' (dicksonTerm a (n + 1))]
  ring

/-- The explicit formula as a sum over `range (n + 1)`; the terms with `n < 2 * i` are `0`. -/
private theorem dickson_one_eq_sum_dicksonTerm (a : R) {n : ℕ} (hn : n ≠ 0) :
    dickson 1 a n = ∑ i ∈ range (n + 1), dicksonTerm a n i := by
  induction n using Nat.twoStepInduction with
  | zero => exact absurd rfl hn
  | one =>
    rw [sum_range_succ, sum_range_one, dicksonTerm_zero_right a one_ne_zero,
      dicksonTerm_eq_zero a (by norm_num), dickson_one, pow_one, add_zero]
  | more n ih₁ ih₂ =>
    rcases eq_or_ne n 0 with rfl | hn₀
    · have h₂₁ : dicksonCoeff 2 1 = 2 := by simpa using dicksonCoeff_eq_choose_add_choose 0 0
      rw [sum_range_succ, sum_range_succ, sum_range_one, dicksonTerm_zero_right a two_ne_zero,
        dicksonTerm_eq_zero a (by norm_num : 0 + 2 < 2 * 2), dickson_two, dicksonTerm, h₂₁]
      simp only [map_mul, map_neg, pow_one, Nat.cast_ofNat, map_ofNat]
      ring
    rw [dickson_add_two, ih₂ (by omega), ih₁ hn₀, sum_dicksonTerm_add_two a hn₀]

/-- **The explicit formula for Dickson polynomials of the first kind**: for `n ≠ 0`,
`D_n(X, a) = ∑_{i ≤ n / 2} dicksonCoeff n i * (-a) ^ i * X ^ (n - 2 * i)` over every commutative
ring (Schinzel, §1.4, Corollary 1; Lidl and Niederreiter, (7.6)). At `n = 0` the formula fails
over `ℤ`: `D_0 = 2`, while the sum is `0`. -/
theorem dickson_one_eq_sum (a : R) {n : ℕ} (hn : n ≠ 0) :
    dickson 1 a n = ∑ i ∈ range (n / 2 + 1),
      C ((dicksonCoeff n i : R) * (-a) ^ i) * X ^ (n - 2 * i) := by
  have hsub := sum_subset (range_subset_range.2 (by omega : n / 2 + 1 ≤ n + 1))
    fun i _ hi => dicksonTerm_eq_zero a (n := n) (i := i) (by simp only [mem_range] at hi; omega)
  rw [dickson_one_eq_sum_dicksonTerm a hn, ← hsub]
  simp only [dicksonTerm]

/-- `D_n(2 X, 1) = 2 T_n(X)` over every commutative ring, for the Chebyshev polynomial `T_n` of
the first kind (Lidl and Niederreiter, (7.7)). -/
theorem dickson_one_one_comp_two_mul_X (n : ℕ) :
    (dickson 1 (1 : R) n).comp (2 * X) = 2 * Chebyshev.T R n := by
  rw [dickson_one_one_eq_chebyshev_C, Chebyshev.C_comp_two_mul_X]

end TauCeti
