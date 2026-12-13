/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Pade.LowestTerms
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order

/-!
# The Padé approximant by its order of contact

A rational function `r = p̂ / q̂` in lowest terms, of type `(m, n)` (`deg p̂ ≤ m`, `deg q̂ ≤ n`), is
the Padé approximant `r_{mn}` of a power series `f` exactly when `f - r = O(z^{m+n+1-d})`, where
`d` is the defect of `r` in `R_{mn}`; in the cross-multiplied form used here, when
`X^{m+n+1-d}` divides `p̂ - f q̂` (`PowerSeries.eq_pade_iff`, Trefethen, Theorem 27.1).

Both directions go through the Padé pair `(X^d p̂, X^d q̂)`, which has type `(m, n)` by the
definition of the defect, and whose order condition is the order condition on `p̂ - f q̂` with `d`
powers of `X` cancelled (`PowerSeries.isPadePair_X_pow_mul_iff`). Conversely, every Padé pair of
`r_{mn}` is `(c p̂, c q̂)` with `deg c ≤ d`, and `c` takes away at most `deg c` powers of `X` from
the order of `p̂ - f q̂`, by the additivity of the order of power series over a ring without zero
divisors (`PowerSeries.X_pow_sub_natDegree_dvd_of_X_pow_dvd_mul`).

## Main results

* `PowerSeries.X_pow_sub_natDegree_dvd_of_X_pow_dvd_mul`: if `X^k ∣ c g` for a nonzero polynomial
  `c`, then `X^{k - deg c} ∣ g`.
* `PowerSeries.isPadePair_X_pow_mul_iff`: `(X^d p̂, X^d q̂)` is a Padé pair iff
  `X^{m+n+1-d} ∣ p̂ - f q̂`.
* `PowerSeries.eq_pade_iff`: a rational function of type `(m, n)` is `r_{mn}` iff
  `X^{m+n+1-d} ∣ p̂ - f q̂`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 27,
  Theorem 27.1.
-/

public section

open Polynomial RatFunc TauCeti

namespace PowerSeries

section NoZeroDivisors

variable {R : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- A nonzero polynomial factor `c` takes away at most `deg c` powers of `X`: if `X^k` divides
`c g` in the power series ring, then `X^{k - deg c}` divides `g`. -/
theorem X_pow_sub_natDegree_dvd_of_X_pow_dvd_mul {c : R[X]} (hc : c ≠ 0) {g : PowerSeries R}
    {k : ℕ} (h : X ^ k ∣ (c : PowerSeries R) * g) : X ^ (k - c.natDegree) ∣ g := by
  rw [X_pow_dvd_iff, ← nat_le_order_iff, order_mul] at h
  rw [X_pow_dvd_iff, ← nat_le_order_iff]
  -- The order of `c` is at most its degree, the index of its leading coefficient.
  have hc' : order (c : PowerSeries R) ≤ c.natDegree :=
    order_le _ (by rwa [Polynomial.coeff_coe, coeff_natDegree, Ne, leadingCoeff_eq_zero])
  have hk := h.trans (add_le_add hc' le_rfl)
  generalize order g = o at hk ⊢
  induction o using ENat.recTopCoe with
  | top => exact le_top
  | coe o =>
    norm_cast at hk ⊢
    omega

end NoZeroDivisors

variable {K : Type*} [Field K] {f : PowerSeries K} {m n : ℕ}

/-- For a rational function `r = p̂ / q̂` of type `(m, n)` with defect `d` in `R_{mn}`, the pair
`(X^d p̂, X^d q̂)` is a Padé pair of type `(m, n)` exactly when `X^{m+n+1-d}` divides
`p̂ - f q̂`. -/
theorem isPadePair_X_pow_mul_iff {r : RatFunc K} (hnum : r.num.natDegree ≤ m)
    (hden : r.denom.natDegree ≤ n) :
    IsPadePair f m n (Polynomial.X ^ rationalDefect m n r * r.num)
        (Polynomial.X ^ rationalDefect m n r * r.denom) ↔
      PowerSeries.X ^ (m + n + 1 - rationalDefect m n r) ∣
        (r.num : PowerSeries K) - f * (r.denom : PowerSeries K) := by
  set d := rationalDefect m n r
  have hd : d ≤ n := rationalDefect_le m n r
  -- The degree bounds hold by the definition of the defect.
  have hdeg : (Polynomial.X ^ d * r.num).natDegree ≤ m ∧
      (Polynomial.X ^ d * r.denom).natDegree ≤ n := by
    rcases eq_or_ne r 0 with hr | hr
    · simp [d, hr, rationalDefect_zero]
    · rw [Polynomial.natDegree_X_pow_mul (hp := num_ne_zero hr),
        Polynomial.natDegree_X_pow_mul (hp := denom_ne_zero r)]
      have := rationalDefect_of_ne_zero m n hr
      omega
  have hX : (PowerSeries.X : PowerSeries K) ^ (m + n + 1) =
      PowerSeries.X ^ d * PowerSeries.X ^ (m + n + 1 - d) := by
    rw [← pow_add]
    congr 1
    omega
  rw [isPadePair_iff, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, hX, show (PowerSeries.X : PowerSeries K) ^ d * (r.num : PowerSeries K) -
      f * (PowerSeries.X ^ d * (r.denom : PowerSeries K)) =
        PowerSeries.X ^ d * ((r.num : PowerSeries K) - f * (r.denom : PowerSeries K)) by ring,
    mul_dvd_mul_iff_left (pow_ne_zero _ PowerSeries.X_ne_zero)]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hdeg.1, hdeg.2,
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (denom_ne_zero r), h⟩⟩

/-- **The Padé approximant by its order of contact** (Trefethen, Theorem 27.1): a rational
function `r = p̂ / q̂` of type `(m, n)`, in lowest terms, is the Padé approximant `r_{mn}` of `f`
exactly when `f - r = O(z^{m+n+1-d})`, `d` the defect of `r` in `R_{mn}`, in the form
`X^{m+n+1-d} ∣ p̂ - f q̂`. Either side forces `q̂(0) ≠ 0`, since `m + n + 1 - d ≥ 1`. -/
theorem eq_pade_iff (f : PowerSeries K) (m n : ℕ) {r : RatFunc K}
    (hnum : r.num.natDegree ≤ m) (hden : r.denom.natDegree ≤ n) :
    r = pade f m n ↔
      PowerSeries.X ^ (m + n + 1 - rationalDefect m n r) ∣
        (r.num : PowerSeries K) - f * (r.denom : PowerSeries K) := by
  constructor
  · rintro rfl
    -- Every Padé pair is `(c p̂, c q̂)` with `deg c` at most the defect.
    obtain ⟨p, q, h⟩ := exists_isPadePair f m n
    obtain ⟨c, hc, hp, hq⟩ := h.exists_eq_mul_num_pade
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact h.den_ne_zero (by rw [hq, zero_mul])
    have hdvd := h.X_pow_dvd
    rw [hp, hq, Polynomial.coe_mul, Polynomial.coe_mul, show (c : PowerSeries K) *
      (pade f m n).num - f * (c * (pade f m n).denom) =
        c * ((pade f m n).num - f * (pade f m n).denom) by ring] at hdvd
    exact (pow_dvd_pow _ (by omega)).trans (X_pow_sub_natDegree_dvd_of_X_pow_dvd_mul hc0 hdvd)
  · intro h
    rw [((isPadePair_X_pow_mul_iff hnum hden).2 h).pade_eq, map_mul, map_mul,
      mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)),
      num_div_denom]

end PowerSeries
