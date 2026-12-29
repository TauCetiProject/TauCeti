/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Generating functions of sequences with a linear recurrence

Let `Q = ∑ Qᵢ Xⁱ` be a polynomial of degree at most `d` over a semiring `R`. A sequence `f : ℕ → R`
satisfies the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for all `n` if and only if
`Q * ∑ f(n) Xⁿ` is a polynomial of degree less than `d`: the left side of the recurrence at `n` is
the coefficient of `X ^ (n + d)` in this product. No condition on the coefficients of `Q` is needed.

## Main results

* `PowerSeries.coeff_add_coe_mul_mk`: the coefficient of `X ^ (n + d)` in `Q * ∑ f(n) Xⁿ` is
  `∑_{i ≤ d} Qᵢ f(n + d - i)`.
* `PowerSeries.coeff_coe_mul_mk_eq_zero_iff`: the coefficients of `Q * ∑ f(n) Xⁿ` vanish from
  `X ^ d` on if and only if `f` satisfies the recurrence.
  `PowerSeries.coeff_coe_mul_mk_natCast_eq_zero`: they vanish if `f` is the restriction to `ℕ` of a
  function that satisfies the recurrence at every integer.
* `PowerSeries.degree_lt_iff_of_coe_mul_mk_eq`: if `Q * ∑ f(n) Xⁿ` is a polynomial `P`, then `P` has
  degree less than `d` if and only if `f` satisfies the recurrence.
* `PowerSeries.exists_coe_mul_mk_eq_iff`: `Q * ∑ f(n) Xⁿ` is a polynomial of degree less than `d` if
  and only if `f` satisfies the recurrence.
* `PowerSeries.coeff_one_sub_C_mul_X_add_C_mul_X_sq_of_three_le`: over a ring, the coefficients of
  `1 - a X + b X²` vanish from `X ^ 3` on.
* `PowerSeries.coeff_add_two_of_mul_one_sub_C_mul_X_add_C_mul_X_sq_eq`: over a commutative ring,
  if `Z (1 - a X + b X²) = P`, then `zₙ₊₂ = a zₙ₊₁ - b zₙ + pₙ₊₂`.
* `PowerSeries.coeff_eq_of_mul_one_sub_C_mul_X_add_C_mul_X_sq_eq`: if moreover the coefficients
  of `P` vanish from `X ^ (m + 2)` on, then the coefficients of `Z` from index `m` on are the
  solution of `uₙ₊₂ = a uₙ₊₁ - b uₙ` with the same values at `m` and `m + 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Theorem 4.1.1, pp. 464–465.
* The statements are adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant,
  Apache 2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, directory
  `EnumerativeCombinatorics/RationalSeries`: `coeff_mk_mul_coe_of_natDegree_le` and
  `exists_degree_lt_mk_mul_eq_iff_satisfiesRecurrence` in `Basic.lean`, and
  `exists_degree_lt_mk_mul_eq_iff` in `MinimalRecurrence.lean`. The statement of
  `PowerSeries.coeff_coe_mul_mk_natCast_eq_zero` is adapted from `coeff_mk_mul_eq_zero` in
  `Reciprocity.lean`.
-/

public section

open Finset
open scoped Polynomial

namespace PowerSeries

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- For a polynomial `Q` of degree at most `d`, the coefficient of `X ^ (n + d)` in
`Q * ∑ f(n) Xⁿ` is `∑_{i ≤ d} Qᵢ f(n + d - i)`. -/
theorem coeff_add_coe_mul_mk {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) (f : ℕ → R) (n : ℕ) :
    coeff (n + d) ((Q : R⟦X⟧) * mk f) = ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) := by
  rw [coeff_coe_mul_eq_sum Q (mk f) (Nat.lt_succ_of_le hQ)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [coeff_X_pow_mul', ite_eq_left (by grind), coeff_mk]

/-- For a polynomial `Q` of degree at most `d`, the coefficients of `Q * ∑ f(n) Xⁿ` vanish from
`X ^ d` on if and only if `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for all `n`. -/
theorem coeff_coe_mul_mk_eq_zero_iff {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) (f : ℕ → R) :
    (∀ m, d ≤ m → coeff m ((Q : R⟦X⟧) * mk f) = 0) ↔
      ∀ n, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0 := by
  simp_rw [← coeff_add_coe_mul_mk hQ]
  exact ⟨fun h n ↦ h _ (Nat.le_add_left d n), fun h m hm ↦ by
    simpa [Nat.sub_add_cancel hm] using h (m - d)⟩

/-- For a polynomial `Q` of degree at most `d` and a function `f` on `ℤ` with
`∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for every integer `n`, the coefficients of `Q * ∑_{n ≥ 0} f(n) Xⁿ`
vanish from `X ^ d` on. -/
theorem coeff_coe_mul_mk_natCast_eq_zero {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) {f : ℤ → R}
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0) {m : ℕ} (hm : d ≤ m) :
    coeff m ((Q : R⟦X⟧) * mk fun n : ℕ ↦ f n) = 0 := by
  refine (coeff_coe_mul_mk_eq_zero_iff hQ _).2 (fun n ↦ ?_) m hm
  rw [← hf n]
  exact sum_congr rfl fun i hi ↦ by rw [Nat.cast_sub (by grind), Nat.cast_add]

/-- If `Q` is a polynomial of degree at most `d` and `Q * ∑ f(n) Xⁿ` is a polynomial `P`, then `P`
has degree less than `d` if and only if `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for all `n`. -/
theorem degree_lt_iff_of_coe_mul_mk_eq {Q P : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) {f : ℕ → R}
    (h : (Q : R⟦X⟧) * mk f = P) :
    P.degree < d ↔ ∀ n, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0 := by
  simp_rw [← coeff_coe_mul_mk_eq_zero_iff hQ, h, Polynomial.coeff_coe,
    Polynomial.degree_lt_iff_coeff_zero]

/-- **Rational series and linear recurrences**: for a polynomial `Q` of degree at most `d`, the
product `Q * ∑ f(n) Xⁿ` is a polynomial of degree less than `d` if and only if
`∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for all `n`. -/
theorem exists_coe_mul_mk_eq_iff {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) (f : ℕ → R) :
    (∃ P : R[X], P.degree < d ∧ (Q : R⟦X⟧) * mk f = P) ↔
      ∀ n, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0 := by
  refine ⟨fun ⟨P, hP, h⟩ ↦ (degree_lt_iff_of_coe_mul_mk_eq hQ h).1 hP, fun h ↦ ?_⟩
  obtain ⟨P, hP, hPQ⟩ := exists_degree_lt_coe_eq _ ((coeff_coe_mul_mk_eq_zero_iff hQ f).2 h)
  exact ⟨P, hP, hPQ.symm⟩

end Semiring

/-! ### Recurrences of order two -/

section Ring

variable [Ring R] {a b : R}

/-- The coefficients of `1 - a X + b X²` vanish from `X³` on. -/
theorem coeff_one_sub_C_mul_X_add_C_mul_X_sq_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    coeff n (1 - C a * X + C b * X ^ 2) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [coeff_one, coeff_X_pow]

end Ring

section CommRing

variable [CommRing R] {Z P : R⟦X⟧} {a b : R}

/-- If `Z (1 - a X + b X²) = P`, the coefficients of `Z` satisfy `zₙ₊₂ = a zₙ₊₁ - b zₙ + pₙ₊₂`. -/
theorem coeff_add_two_of_mul_one_sub_C_mul_X_add_C_mul_X_sq_eq
    (h : Z * (1 - C a * X + C b * X ^ 2) = P) (n : ℕ) :
    coeff (n + 2) Z = a * coeff (n + 1) Z - b * coeff n Z + coeff (n + 2) P := by
  have hZ : Z * (1 - C a * X + C b * X ^ 2) = Z - C a * (Z * X) + C b * (Z * X ^ 2) := by ring
  rw [← h, hZ, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_mul_X, coeff_mul_X_pow]
  ring

/-- If `Z (1 - a X + b X²) = P`, then `z₁ = a z₀ + p₁`. -/
theorem coeff_one_of_mul_one_sub_C_mul_X_add_C_mul_X_sq_eq
    (h : Z * (1 - C a * X + C b * X ^ 2) = P) :
    coeff 1 Z = a * coeff 0 Z + coeff 1 P := by
  have hZ : Z * (1 - C a * X + C b * X ^ 2) = Z - C a * (Z * X) + C b * (Z * X ^ 2) := by ring
  rw [← h, hZ, map_add, map_sub, coeff_C_mul, coeff_C_mul, ← zero_add 1, coeff_succ_mul_X,
    coeff_mul_X_pow', ite_eq_right (by norm_num)]
  ring

/-- If `Z (1 - a X + b X²) = P` and the coefficients of `P` vanish from `X ^ (m + 2)` on, then
from index `m` on the coefficients of `Z` are the solution `u` of `uₙ₊₂ = a uₙ₊₁ - b uₙ` with
`u m = zₘ` and `u (m + 1) = zₘ₊₁`. -/
theorem coeff_eq_of_mul_one_sub_C_mul_X_add_C_mul_X_sq_eq {u : ℕ → R} {m : ℕ}
    (h : Z * (1 - C a * X + C b * X ^ 2) = P) (hP : ∀ n, m + 2 ≤ n → coeff n P = 0)
    (hu : ∀ n, m ≤ n → u (n + 2) = a * u (n + 1) - b * u n)
    (h₀ : coeff m Z = u m) (h₁ : coeff (m + 1) Z = u (m + 1)) {n : ℕ} (hn : m ≤ n) :
    coeff n Z = u n := by
  have key (k : ℕ) : coeff (m + k) Z = u (m + k) ∧ coeff (m + k + 1) Z = u (m + k + 1) := by
    induction k with
    | zero => exact ⟨h₀, h₁⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + (k + 1) + 1 = m + k + 2 by omega,
        coeff_add_two_of_mul_one_sub_C_mul_X_add_C_mul_X_sq_eq h, ih.1, ih.2, hP _ (by omega),
        add_zero, hu _ (by omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (key k).1

end CommRing

end PowerSeries
