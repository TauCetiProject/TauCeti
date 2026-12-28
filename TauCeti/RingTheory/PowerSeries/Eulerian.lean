/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Polynomial.Eulerian
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The power series `∑ₖ (k + c)ᵐ Xᵏ` and the Eulerian polynomials

Over a commutative ring `R`, the series `∑ₖ (k + c)ᵐ Xᵏ` is the rational function
`P_m(X; c) / (1 - X)^(m + 1)`, where `P_m(X; c)` is the shifted Eulerian polynomial
`TauCeti.shiftedEulerianPolynomial c m`. For `c = 1` the numerator is the Eulerian polynomial. This
is the formal counterpart of the evaluation of polylogarithms and Lerch transcendents at
nonpositive integers.

Expanding `(k + c + d)ᵐ` by the binomial theorem gives an addition formula in the shift. Together
with `TauCeti.X_mul_shiftedEulerianPolynomial_add_one_left`, it determines the exponential
generating function of the polynomials `P_m(X; c)`.

## Main results

* `TauCeti.powerSeries_mk_add_pow_mul_one_sub_X_pow`:
  `(∑ₖ (k + c)ᵐ Xᵏ) (1 - X)^(m + 1) = P_m(X; c)`.
* `TauCeti.powerSeries_mk_add_one_pow_mul_one_sub_X_pow`: the case `c = 1`, for the
  Eulerian polynomials.
* `TauCeti.powerSeries_mk_pow_mul_one_sub_X_pow`: the case `c = 0`, that is
  `(∑ₖ kᵐ Xᵏ) (1 - X)^(m + 1) = X A_m(X)` for `m ≠ 0`.
* `TauCeti.shiftedEulerianPolynomial_add_left`:
  `P_m(X; c + d) = ∑ⱼ (m choose j) P_j(X; c) (d (1 - X))^(m - j)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, §1.4, Proposition 1.4.4, equation (1.37), for the case `c = 0`.
* J. C. Lagarias and W.-C. W. Li, *The Lerch zeta function III. Polylogarithms and special values*,
  arXiv:1506.06161, §5, Theorem 5.1, for the shifted form.
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0),
  `EnumerativeCombinatorics/Permutation/EulerianNumber.lean`, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa: `mk_pow_mul_one_sub_X_pow` is the case `c = 0` over
  `ℤ`, `X_mul_derivative_mk_pow` is the step from `m` to `m + 1` used in the proof here, and the
  proof of `TauCeti.shiftedEulerianPolynomial_add_left` follows `X_mul_sum_choose_mk_pow` and
  `map_eulerianPoly_eq_X_mul_sum`.
-/

public section

namespace TauCeti

open PowerSeries

variable {R : Type*} [CommRing R]

/-- **The generating function of the powers of `k + c`**:
`∑ₖ (k + c)ᵐ Xᵏ = P_m(X; c) / (1 - X)^(m + 1)`, with the denominator cleared, where `P_m(X; c)` is
the shifted Eulerian polynomial. -/
theorem powerSeries_mk_add_pow_mul_one_sub_X_pow (c : R) (m : ℕ) :
    (mk fun k : ℕ => ((k : R) + c) ^ m) * (1 - X) ^ (m + 1) =
      (shiftedEulerianPolynomial c m : R⟦X⟧) := by
  induction m with
  | zero => simpa [Pi.one_def] using mk_one_mul_one_sub_eq_one R
  | succ m ih =>
    -- `X ∂_X + c` multiplies the `k`-th coefficient by `k + c`.
    have hS : (mk fun k : ℕ => ((k : R) + c) ^ (m + 1)) =
        X * d⁄dX (mk fun k : ℕ => ((k : R) + c) ^ m) +
          C c * mk fun k : ℕ => ((k : R) + c) ^ m := by
      ext k
      rw [map_add, coeff_X_mul_derivative, coeff_C_mul]
      simp only [coeff_mk]
      ring
    rw [hS]
    generalize (mk fun k : ℕ => ((k : R) + c) ^ m) = S at ih ⊢
    have hP := congrArg (d⁄dX) ih
    rw [derivative_coe] at hP
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, derivative_X,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at hP
    simp only [shiftedEulerianPolynomial_succ, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one, ← ih, ← hP]
    simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring

variable (R) in
/-- `∑ₖ (k + 1)ᵐ Xᵏ = A_m(X) / (1 - X)^(m + 1)`, with the denominator cleared, where `A_m` is the
Eulerian polynomial `TauCeti.eulerianPolynomial m`. -/
theorem powerSeries_mk_add_one_pow_mul_one_sub_X_pow (m : ℕ) :
    (mk fun k : ℕ => ((k : R) + 1) ^ m) * (1 - X) ^ (m + 1) =
      ((eulerianPolynomial m).map (Int.castRingHom R) : R⟦X⟧) := by
  rw [powerSeries_mk_add_pow_mul_one_sub_X_pow, shiftedEulerianPolynomial_one_left]

variable (R) in
/-- `∑ₖ kᵐ Xᵏ = X A_m(X) / (1 - X)^(m + 1)` for `m ≠ 0`, with the denominator cleared, where `A_m`
is the Eulerian polynomial `TauCeti.eulerianPolynomial m`. For `m = 0` the numerator is `1`. -/
theorem powerSeries_mk_pow_mul_one_sub_X_pow {m : ℕ} (hm : m ≠ 0) :
    (mk fun k : ℕ => (k : R) ^ m) * (1 - X) ^ (m + 1) =
      X * ((eulerianPolynomial m).map (Int.castRingHom R) : R⟦X⟧) := by
  simpa [shiftedEulerianPolynomial_zero_left hm] using
    powerSeries_mk_add_pow_mul_one_sub_X_pow (0 : R) m

/-- **Addition formula** for the shifted Eulerian polynomials:
`P_n(X; c + d) = ∑ⱼ (n choose j) P_j(X; c) (d (1 - X))^(n - j)`. -/
theorem shiftedEulerianPolynomial_add_left (c d : R) (n : ℕ) :
    shiftedEulerianPolynomial (c + d) n =
      ∑ j ∈ Finset.range (n + 1), n.choose j •
        (shiftedEulerianPolynomial c j *
          (Polynomial.C d * (1 - Polynomial.X)) ^ (n - j)) := by
  have hS : (mk fun k : ℕ => ((k : R) + (c + d)) ^ n) =
      ∑ j ∈ Finset.range (n + 1), n.choose j •
        (C (d ^ (n - j)) * mk fun k : ℕ => ((k : R) + c) ^ j) := by
    ext k
    simp only [map_sum, map_nsmul, coeff_C_mul, coeff_mk, ← add_assoc, add_pow _ d]
    exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul]; ring
  rw [← Polynomial.coe_inj, ← powerSeries_mk_add_pow_mul_one_sub_X_pow, hS, Finset.sum_mul,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  simp only [map_nsmul, map_mul, map_pow, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X,
    ← powerSeries_mk_add_pow_mul_one_sub_X_pow, Nat.add_sub_cancel_left, smul_mul_assoc, mul_pow]
  ring

end TauCeti
