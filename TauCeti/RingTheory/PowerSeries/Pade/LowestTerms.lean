/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Defect
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# The Padé approximant in lowest terms

Write the Padé approximant `r_{mn} = pade f m n` of a power series `f` over a field in lowest
terms, `r_{mn} = p̂ / q̂` with `p̂ = (pade f m n).num` and `q̂ = (pade f m n).denom` relatively
prime and `q̂` monic. Then `q̂(0) ≠ 0`, `(p̂, q̂)` is of type `(m, n)`, and every Padé pair of type
`(m, n)` is `(c p̂, c q̂)` for a polynomial `c` whose degree is at most the defect of `r_{mn}` in
`R_{mn}`. In particular a power series that is itself a rational function `p₀ / q₀` of type
`(m, n)` is its own Padé approximant.

The denominator `q̂` cannot vanish at `0`: otherwise `p̂(0) ≠ 0` by coprimality, so `p̂ - f q̂` is a
unit of the power series ring, and for a Padé pair `(c p̂, c q̂)` the order condition
`X^{m+n+1} ∣ c (p̂ - f q̂)` forces `X^{m+n+1} ∣ c`, impossible for `c ≠ 0` of degree at most `n`.

## Main results

* `PowerSeries.IsPadePair.exists_eq_mul_num_pade`: every Padé pair is `(c p̂, c q̂)` with
  `deg c` at most the defect.
* `PowerSeries.natDegree_num_pade_le`, `PowerSeries.natDegree_denom_pade_le`: `(p̂, q̂)` is of
  type `(m, n)`.
* `PowerSeries.eval_zero_denom_pade_ne_zero`: `q̂(0) ≠ 0`.
* `PowerSeries.pade_lowest_terms`: the four statements together.
* `PowerSeries.pade_eq_of_rational`: if `f q₀ = p₀` with `q₀ ≠ 0`, `deg p₀ ≤ m` and
  `deg q₀ ≤ n`, then `pade f m n = p₀ / q₀`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 27,
  Theorems 27.2 and 27.4, (27.12).
-/

public section

open Polynomial RatFunc

namespace PowerSeries

variable {K : Type*} [Field K] {f : PowerSeries K} {m n : ℕ} {p q : K[X]}

/-- **Every Padé pair is a multiple of the reduced approximant**: a Padé pair `(p, q)` of type
`(m, n)` is `(c p̂, c q̂)` for the numerator `p̂` and denominator `q̂` of `pade f m n` in lowest
terms and a polynomial `c` of degree at most the defect of `pade f m n` in `R_{mn}`. -/
theorem IsPadePair.exists_eq_mul_num_pade (h : IsPadePair f m n p q) :
    ∃ c : K[X], c.natDegree ≤ rationalDefect m n (pade f m n) ∧
      p = c * (pade f m n).num ∧ q = c * (pade f m n).denom := by
  obtain ⟨c, hp, hq⟩ :=
    TauCeti.RatFunc.exists_eq_mul_num_and_eq_mul_denom h.den_ne_zero h.pade_eq
  refine ⟨c, ?_, hp, hq⟩
  have hc : c ≠ 0 := by rintro rfl; exact h.den_ne_zero (by simp [hq])
  have hdq := h.natDegree_den_le
  rw [hq, natDegree_mul hc (denom_ne_zero _)] at hdq
  rcases eq_or_ne (pade f m n) 0 with hr | hr
  · rw [hr, rationalDefect_zero]
    omega
  · have hdp := h.natDegree_num_le
    rw [hp, natDegree_mul hc (num_ne_zero hr)] at hdp
    rw [rationalDefect_of_ne_zero m n hr]
    omega

/-- The numerator of `pade f m n` in lowest terms has degree at most `m`. -/
theorem natDegree_num_pade_le (f : PowerSeries K) (m n : ℕ) :
    (pade f m n).num.natDegree ≤ m := by
  obtain ⟨p, q, h⟩ := exists_isPadePair f m n
  obtain ⟨c, -, hp, hq⟩ := h.exists_eq_mul_num_pade
  rcases eq_or_ne (pade f m n).num 0 with h0 | h0
  · simp [h0]
  have hc : c ≠ 0 := by rintro rfl; exact h.den_ne_zero (by simp [hq])
  exact (natDegree_le_of_dvd (dvd_mul_left _ c) (mul_ne_zero hc h0)).trans
    (hp ▸ h.natDegree_num_le)

/-- The denominator of `pade f m n` in lowest terms has degree at most `n`. -/
theorem natDegree_denom_pade_le (f : PowerSeries K) (m n : ℕ) :
    (pade f m n).denom.natDegree ≤ n := by
  obtain ⟨p, q, h⟩ := exists_isPadePair f m n
  obtain ⟨c, -, -, hq⟩ := h.exists_eq_mul_num_pade
  exact (natDegree_le_of_dvd (dvd_mul_left _ c) (hq ▸ h.den_ne_zero)).trans
    (hq ▸ h.natDegree_den_le)

/-- **The reduced denominator does not vanish at `0`**: `(pade f m n).denom.eval 0 ≠ 0`. -/
theorem eval_zero_denom_pade_ne_zero (f : PowerSeries K) (m n : ℕ) :
    (pade f m n).denom.eval 0 ≠ 0 := by
  intro h0
  obtain ⟨p, q, h⟩ := exists_isPadePair f m n
  obtain ⟨c, -, hp, hq⟩ := h.exists_eq_mul_num_pade
  set N := (pade f m n).num
  set D := (pade f m n).denom
  have hD : D.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
  -- the numerator does not vanish at `0`, as `X` would divide both `N` and `D`
  have hN : N.coeff 0 ≠ 0 := fun hN ↦ not_isUnit_X <|
    (isCoprime_num_denom (pade f m n)).isUnit_of_dvd' (Polynomial.X_dvd_iff.2 hN)
      (Polynomial.X_dvd_iff.2 hD)
  have hunit : IsUnit ((N : PowerSeries K) - f * (D : PowerSeries K)) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
    simpa [Polynomial.coeff_coe, hD] using hN.isUnit
  have hdvd : PowerSeries.X ^ (m + n + 1) ∣ (c : PowerSeries K) := by
    have hX := h.X_pow_dvd
    rw [hp, hq, Polynomial.coe_mul, Polynomial.coe_mul,
      show (c : PowerSeries K) * N - f * (c * D) = c * (N - f * D) by ring] at hX
    exact hunit.dvd_mul_right.1 hX
  -- so `c = 0`, since its coefficients below `m + n + 1` vanish and `deg c ≤ n`
  have hc : c = 0 := by
    ext k
    rcases lt_or_ge k (m + n + 1) with hk | hk
    · simpa [Polynomial.coeff_coe] using PowerSeries.X_pow_dvd_iff.1 hdvd k hk
    · exact coeff_eq_zero_of_natDegree_lt (((natDegree_le_of_dvd ⟨_, hq⟩ h.den_ne_zero).trans
        h.natDegree_den_le).trans_lt (by omega))
  exact h.den_ne_zero (by rw [hq, hc, zero_mul])

/-- **The Padé approximant in lowest terms**: `r_{mn} = p̂ / q̂` in lowest terms has
`q̂(0) ≠ 0` and is of type `(m, n)`, and every Padé pair is `(c p̂, c q̂)` with `deg c` at most
the defect of `r_{mn}` in `R_{mn}`. -/
theorem pade_lowest_terms (f : PowerSeries K) (m n : ℕ) :
    (pade f m n).denom.eval 0 ≠ 0 ∧ (pade f m n).num.natDegree ≤ m ∧
      (pade f m n).denom.natDegree ≤ n ∧
      ∀ p q : K[X], IsPadePair f m n p q → ∃ c : K[X],
        c.natDegree ≤ rationalDefect m n (pade f m n) ∧
          p = c * (pade f m n).num ∧ q = c * (pade f m n).denom :=
  ⟨eval_zero_denom_pade_ne_zero f m n, natDegree_num_pade_le f m n, natDegree_denom_pade_le f m n,
    fun _ _ h ↦ h.exists_eq_mul_num_pade⟩

/-- **A rational power series is its own Padé approximant**: if `f q₀ = p₀` with `q₀ ≠ 0`,
`deg p₀ ≤ m` and `deg q₀ ≤ n`, then `pade f m n = p₀ / q₀`. -/
theorem pade_eq_of_rational (f : PowerSeries K) {p₀ q₀ : K[X]} (hq₀ : q₀ ≠ 0)
    (hf : f * (q₀ : PowerSeries K) = (p₀ : PowerSeries K)) {m n : ℕ}
    (hm : p₀.natDegree ≤ m) (hn : q₀.natDegree ≤ n) :
    pade f m n = algebraMap K[X] (RatFunc K) p₀ / algebraMap K[X] (RatFunc K) q₀ :=
  IsPadePair.pade_eq (isPadePair_iff.2 ⟨hm, hn, hq₀, by rw [hf, sub_self]; exact dvd_zero _⟩)

end PowerSeries
