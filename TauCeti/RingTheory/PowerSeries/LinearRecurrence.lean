/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.LinearRecurrence.NatShift
import TauCeti.Algebra.LinearRecurrence.IntShift
import TauCeti.Algebra.Polynomial.Reverse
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
* `TauCeti.sum_coeff_mul_natCast_eq_zero`: a recurrence for a function on `ℤ` restricts to `ℕ`.
* `PowerSeries.degree_lt_iff_of_coe_mul_mk_eq`: if `Q * ∑ f(n) Xⁿ` is a polynomial `P`, then `P` has
  degree less than `d` if and only if `f` satisfies the recurrence.
* `PowerSeries.exists_coe_mul_mk_eq_iff`: `Q * ∑ f(n) Xⁿ` is a polynomial of degree less than `d` if
  and only if `f` satisfies the recurrence.
* `PowerSeries.isGreatest_sum_coeff_mul_ne_zero`: if `Q * ∑ f(n) Xⁿ` is a polynomial `P` of degree
  at least `d`, then the recurrence fails for the last time at `deg P - d`.
* `PowerSeries.coeff_coe_mul_mk_eq_add_sum`: the coefficient of `X ^ n` in `Q * ∑ f(m) Xᵐ` is
  `Q₀ f(n) + ∑_{1 ≤ i ≤ min(n, d)} Qᵢ f(n - i)`.
* `PowerSeries.coe_mul_mk_eq_iff`: over a ring, if `Q` has constant coefficient `1`, then
  `Q * ∑ f(m) Xᵐ = P` if and only if `f(n) = Pₙ - ∑_{1 ≤ i ≤ min(n, d)} Qᵢ f(n - i)` for all `n`.
* `PowerSeries.coeff_add_coe_reflect_mul_mk`: for a polynomial `g` of degree at most `d`, the
  coefficient of `X ^ (n + d)` in `g.reflect d * ∑ f(n) Xⁿ` is the value at `n` of the sequence
  that `g`, evaluated at the shift of sequences, makes of `f`.
* `PowerSeries.aeval_funLeft_succ_tail_eq_zero_iff_exists_degree_lt`: `g`, evaluated at the shift,
  annihilates the tail `n ↦ f(n + k)` if and only if `g.reflect d * ∑ f(n) Xⁿ` is a polynomial of
  degree less than `d + k`.
* `PowerSeries.aeval_funLeft_succ_reflect_tail_eq_zero_iff`: if `(∑ f(n) Xⁿ) * Q = P`, then the
  recurrence read off from `Q` holds from index `k` on if and only if `P` has degree less than
  `d + k`.
* `PowerSeries.aeval_funLeft_succ_reverse_eq_zero_iff`: if `(∑ f(n) Xⁿ) * Q = P` with `Q ≠ 0`, then
  the reversed polynomial `Q.reverse`, evaluated at the shift, annihilates `f` if and only if
  `deg P < deg Q`.
* `Polynomial.aeval_funLeft_add_one_reflect_apply`: `Q.reflect d`, evaluated at the shift of
  functions on `ℤ`, sends `f` to `n ↦ ∑_{i ≤ d} Qᵢ f(n + d - i)`.
* `Finset.aeval_funLeft_succ_prod_X_sub_C_pow_eq_zero_iff_exists_degree_lt`: over a commutative
  ring, `∏ i ∈ s, (X - a i) ^ m i`, evaluated at the shift, annihilates `f` if and only if
  `(∑ f(n) Xⁿ) * ∏ i ∈ s, (1 - a i X) ^ m i` is a polynomial of degree less than `∑ i ∈ s, m i`.
* `PowerSeries.coeff_one_sub_C_mul_X_add_C_mul_X_sq_of_three_le`: over a ring, the coefficients of
  `1 - a X + b X²` vanish from `X ^ 3` on.
* `PowerSeries.coeff_add_two_of_mul_one_sub_C_mul_X_add_C_mul_X_sq_eq`: over a commutative ring,
  if `Z (1 - a X + b X²) = P`, then `zₙ₊₂ = a zₙ₊₁ - b zₙ + pₙ₊₂`.
* `PowerSeries.coeff_eq_of_mul_one_sub_C_mul_X_add_C_mul_X_sq_eq`: if moreover the coefficients
  of `P` vanish from `X ^ (m + 2)` on, then the coefficients of `Z` from index `m` on are the
  solution of `uₙ₊₂ = a uₙ₊₁ - b uₙ` with the same values at `m` and `m + 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Theorem 4.1.1, pp. 464–465;
  Proposition 4.2.2 (the last failure of the recurrence is in part (ii)) and equation (4.8),
  pp. 539–540 of the author's version.
* The statements are adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant,
  Apache 2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, directory
  `EnumerativeCombinatorics/RationalSeries`: `coeff_mk_mul_coe_of_natDegree_le` and
  `exists_degree_lt_mk_mul_eq_iff_satisfiesRecurrence` in `Basic.lean`, and
  `exists_degree_lt_mk_mul_eq_iff` in `MinimalRecurrence.lean`. From `ExceptionalSet.lean` in the
  same directory, `isGreatest_not_recurrence_max'_support_exceptionalCorrection` is adapted as
  `isGreatest_sum_coeff_mul_ne_zero` and, for polynomials in the shift, as
  `aeval_funLeft_succ_reflect_tail_eq_zero_iff`; and `apply_eq_neg_sum_add_coeff_of_mk_mul_eq` is
  adapted as `coe_mul_mk_eq_iff`. The equivalence of the fraction and the recurrence in
  `tfae_mk_mul_eq_satisfiesRecurrence_expPolySum` in `ExpPolySum.lean` is adapted as
  `Finset.aeval_funLeft_succ_prod_X_sub_C_pow_eq_zero_iff_exists_degree_lt`.
-/

public section

open Finset
open scoped Polynomial

namespace TauCeti

/-- If a function `f` on `ℤ` satisfies the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every
natural number `n`, with the subtraction in `ℤ`, then the restriction of `f` to `ℕ` satisfies it,
with the subtraction in `ℕ`. -/
theorem sum_coeff_mul_natCast_eq_zero {R : Type*} [Semiring R] {Q : R[X]} {d : ℕ} {f : ℤ → R}
    (hf : ∀ n : ℕ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0) (n : ℕ) :
    ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i : ℕ) = 0 := by
  rw [← hf n]
  exact sum_congr rfl fun i hi ↦ by rw [Nat.cast_sub (by grind), Nat.cast_add]

end TauCeti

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

/-- Let `Q` be a polynomial of degree at most `d` and let `Q * ∑ f(n) Xⁿ` be a polynomial `P` of
degree at least `d`; for `d = 0` this means `P ≠ 0`. Then `deg P - d` is the largest `n` at which
the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` fails. -/
theorem isGreatest_sum_coeff_mul_ne_zero {Q P : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) {f : ℕ → R}
    (h : (Q : R⟦X⟧) * mk f = P) (hd : d ≤ P.degree) :
    IsGreatest {n | ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) ≠ 0} (P.natDegree - d) := by
  have hP : P ≠ 0 := by rintro rfl; simp at hd
  simp_rw [← coeff_add_coe_mul_mk hQ, h, Polynomial.coeff_coe]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · simpa [Nat.sub_add_cancel (Polynomial.le_natDegree_of_coe_le_degree hd)] using hP
  · exact Nat.le_sub_of_add_le (Polynomial.le_natDegree_of_ne_zero hn)

/-- For a polynomial `Q` of degree at most `d`, the coefficient of `X ^ n` in `Q * ∑ f(m) Xᵐ` is
`Q₀ f(n) + ∑_{1 ≤ i ≤ min(n, d)} Qᵢ f(n - i)`. -/
theorem coeff_coe_mul_mk_eq_add_sum {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) (f : ℕ → R) (n : ℕ) :
    coeff n ((Q : R⟦X⟧) * mk f) =
      Q.coeff 0 * f n + ∑ i ∈ Icc 1 (min n d), Q.coeff i * f (n - i) := by
  have hs : {i ∈ range (d + 1) | i ≤ n} = insert 0 (Icc 1 (min n d)) := by grind
  rw [coeff_coe_mul_eq_sum Q (mk f) (Nat.lt_succ_of_le hQ)]
  simp only [coeff_X_pow_mul', coeff_mk, mul_ite, mul_zero, ← sum_filter, hs]
  rw [sum_insert (by simp), Nat.sub_zero]

end Semiring

section Ring

variable [Ring R]

/-- **The recurrence of the coefficients of a fraction**: let `Q` be a polynomial of degree at most
`d` with constant coefficient `1`, and let `P` be a power series. Then `Q * ∑ f(m) Xᵐ = P` if and
only if `f(n) = Pₙ - ∑_{1 ≤ i ≤ min(n, d)} Qᵢ f(n - i)` for all `n`. -/
theorem coe_mul_mk_eq_iff {Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d) (hQ₀ : Q.coeff 0 = 1)
    {f : ℕ → R} {P : R⟦X⟧} :
    (Q : R⟦X⟧) * mk f = P ↔
      ∀ n, f n = coeff n P - ∑ i ∈ Icc 1 (min n d), Q.coeff i * f (n - i) := by
  simp_rw [PowerSeries.ext_iff, coeff_coe_mul_mk_eq_add_sum hQ, hQ₀, one_mul, eq_sub_iff_add_eq]

end Ring

/-! ### Polynomials in the shift of sequences -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- For a polynomial `g` of degree at most `d`, the coefficient of `X ^ (n + d)` in
`g.reflect d * ∑ f(n) Xⁿ` is the value at `n` of `g`, evaluated at the shift of sequences and
applied to `f`. -/
theorem coeff_add_coe_reflect_mul_mk {g : R[X]} {d : ℕ} (hg : g.natDegree ≤ d) (f : ℕ → R)
    (n : ℕ) : coeff (n + d) ((g.reflect d : R⟦X⟧) * mk f) =
      Polynomial.aeval (LinearMap.funLeft R R Nat.succ) g f n := by
  rw [coeff_add_coe_mul_mk (Polynomial.natDegree_reflect_le_of_natDegree_le hg),
    Polynomial.aeval_funLeft_succ_apply_of_natDegree_le hg, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega), smul_eq_mul]
  congr <;> omega

/-- A polynomial `g` of degree at most `d`, evaluated at the shift of sequences, annihilates the
tail `n ↦ f (n + k)` if and only if `g.reflect d * ∑ f(n) Xⁿ` is a polynomial of degree less than
`d + k`. -/
theorem aeval_funLeft_succ_tail_eq_zero_iff_exists_degree_lt {g : R[X]} {d : ℕ}
    (hg : g.natDegree ≤ d) (f : ℕ → R) (k : ℕ) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ) g (fun n ↦ f (n + k)) = 0 ↔
      ∃ P : R[X], P.degree < (d + k : ℕ) ∧ (g.reflect d : R⟦X⟧) * mk f = P := by
  have key (n : ℕ) : Polynomial.aeval (LinearMap.funLeft R R Nat.succ) g (fun n ↦ f (n + k)) n =
      coeff (n + (d + k)) ((g.reflect d : R⟦X⟧) * mk f) := by
    rw [add_comm d, ← add_assoc, coeff_add_coe_reflect_mul_mk hg]
    simp only [Polynomial.aeval_funLeft_succ_apply, add_right_comm]
  have hd := (Polynomial.natDegree_reflect_le_of_natDegree_le hg).trans (Nat.le_add_right d k)
  rw [exists_coe_mul_mk_eq_iff hd]
  simp only [funext_iff, key, Pi.zero_apply, coeff_add_coe_mul_mk hd]

/-- Let `(∑ f(n) Xⁿ) * Q = P` with `Q` of degree at most `d`. The recurrence
`∑_{i ≤ d} Qᵢ f(n + d - i) = 0` read off from `Q` holds for all `n ≥ k` if and only if `P` has
degree less than `d + k`. Here `P` and `Q` need not be coprime. -/
theorem aeval_funLeft_succ_reflect_tail_eq_zero_iff {P Q : R[X]} {d : ℕ} (hQ : Q.natDegree ≤ d)
    {f : ℕ → R} (hf : mk f * (Q : R⟦X⟧) = P) (k : ℕ) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ) (Q.reflect d) (fun n ↦ f (n + k)) = 0 ↔
      P.degree < (d + k : ℕ) := by
  rw [aeval_funLeft_succ_tail_eq_zero_iff_exists_degree_lt
    (Polynomial.natDegree_reflect_le_of_natDegree_le hQ), Polynomial.reflect_reflect, mul_comm, hf]
  simp

/-- Let `(∑ f(n) Xⁿ) * Q = P` with `Q ≠ 0`. The reversed polynomial `Q.reverse`, evaluated at the
shift of sequences, annihilates `f` if and only if `deg P < deg Q`. Here `P` and `Q` need not be
coprime. -/
theorem aeval_funLeft_succ_reverse_eq_zero_iff {P Q : R[X]} (hQ : Q ≠ 0) {f : ℕ → R}
    (hf : mk f * (Q : R⟦X⟧) = P) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ) Q.reverse f = 0 ↔ P.degree < Q.degree := by
  simpa [Polynomial.reverse, ← Polynomial.degree_eq_natDegree hQ] using
    aeval_funLeft_succ_reflect_tail_eq_zero_iff le_rfl hf 0

/-- Let `Q` be a polynomial of degree at most `d`. The reflection `Q.reflect d`, evaluated at the
shift of functions on `ℤ`, sends `f` to `n ↦ ∑_{i ≤ d} Qᵢ f(n + d - i)`. So it annihilates `f` if
and only if `f` satisfies the recurrence read off from `Q` at every integer. -/
theorem _root_.Polynomial.aeval_funLeft_add_one_reflect_apply {Q : R[X]} {d : ℕ}
    (hQ : Q.natDegree ≤ d) (f : ℤ → R) (n : ℤ) :
    Polynomial.aeval (LinearMap.funLeft R R fun j : ℤ ↦ j + 1) (Q.reflect d) f n =
      ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) := by
  -- Apply the functional `T ↦ T f n` to the reflected polynomial in the shift.
  have h := Polynomial.linearMap_aeval_reflect (LinearMap.proj n ∘ₗ LinearMap.applyₗ f)
    (LinearMap.funLeft R R fun j : ℤ ↦ j + 1) hQ
  have h₀ := coeff_add_coe_mul_mk hQ (fun k ↦ f (n + k)) 0
  simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.proj_apply,
    TauCeti.funLeft_add_one_pow_apply] at h
  simp only [Nat.zero_add] at h₀
  rw [h, h₀]
  exact sum_congr rfl fun i hi ↦ by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hi)), add_sub_assoc]

end CommSemiring

section CommRing

variable [CommRing R]

/-- The product `∏ i ∈ s, (X - a i) ^ m i`, evaluated at the shift of sequences, annihilates `f` if
and only if `(∑ f(n) Xⁿ) * ∏ i ∈ s, (1 - a i X) ^ m i` is a polynomial of degree less than
`∑ i ∈ s, m i`. The `a i` need not be distinct or nonzero. -/
theorem _root_.Finset.aeval_funLeft_succ_prod_X_sub_C_pow_eq_zero_iff_exists_degree_lt {ι : Type*}
    (s : Finset ι) (a : ι → R) (m : ι → ℕ) (f : ℕ → R) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ)
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)) ^ m i) f = 0 ↔
      ∃ P : R[X], P.degree < (∑ i ∈ s, m i : ℕ) ∧
        mk f * ((∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X) ^ m i : R[X]) : R⟦X⟧) = P := by
  have hdeg (i : ι) : ((Polynomial.X - Polynomial.C (a i)) ^ m i).natDegree ≤ m i := by
    simpa using Polynomial.natDegree_pow_le_of_le (m i) (Polynomial.natDegree_X_sub_C_le (a i))
  have h := aeval_funLeft_succ_tail_eq_zero_iff_exists_degree_lt
    ((Polynomial.natDegree_prod_le s _).trans (sum_le_sum fun i _ ↦ hdeg i)) f 0
  rw [Polynomial.reflect_prod _ _ _ fun i _ ↦ hdeg i] at h
  simpa only [add_zero, Polynomial.reflect_X_sub_C_pow, mul_comm] using h

end CommRing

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
