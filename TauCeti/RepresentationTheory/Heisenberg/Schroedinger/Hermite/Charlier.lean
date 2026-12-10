/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Hermite.MatrixElement
public import TauCeti.RingTheory.Polynomial.Charlier
import TauCeti.Analysis.Complex.Sqrt

/-!
# The Hermite matrix elements of a translation as Charlier polynomials

At `y = z = 0` the Schrödinger operator `U(x, 0, 0)` is the translation `f ↦ f(· + x)`, and its
matrix elements in the Hermite basis are Charlier polynomials: for `x > 0` and `a = x²/2`,

  `E_{kn}(x, 0, 0) = (-1)^k (k! n!)^{-1/2} a^{(k+n)/2} e^{-a/2} c_k(n; a)`

(`TauCeti.hermiteMatrixElement_charlier`). This follows from the Laguerre form of `E_{kn}`
(`TauCeti.hermiteMatrixElement`), the Laguerre form of the Charlier polynomials
(`Polynomial.charlier_eq_laguerre`) and their duality `c_k(n; a) = c_n(k; a)`
(`Polynomial.charlier_symm`). For `x < 0` the factor `a^{(k+n)/2} = |x/√2|^{k+n}` loses the sign
`(-1)^{k+n}`, and at `x = 0` the Charlier polynomial is a junk value, so `x > 0` is needed.

## Main results

* `TauCeti.hermiteMatrixElement_charlier`: the Charlier form of the Hermite matrix elements of a
  positive translation.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §12.1.8, (4)–(5), p. 421.
* A. U. Klimyk and N. Ya. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Part II, Chapter 6, §1.4, (5), p. 239 (where the exponent
  `(n + k)/2` is misprinted as `(m + k)/2`).

The statement is adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/AffineHeisenberg/Charlier.lean` (`hermiteMatrixElement_charlier`); the proof is rewritten
on main's Laguerre form of the matrix elements and of the Charlier polynomials.
-/

public section

open Complex Polynomial
open scoped Nat

namespace TauCeti

/-- **The Hermite matrix elements of a translation as Charlier polynomials**: for `x > 0` and
`a = x²/2`, `E_{kn}(x, 0, 0) = (-1)^k (k! n!)^{-1/2} a^{(k+n)/2} e^{-a/2} c_k(n; a)`, where
`c_k(·; a)` is the Charlier polynomial. -/
theorem hermiteMatrixElement_charlier (x : ℝ) (hx : 0 < x) (k n : ℕ) :
    hermiteMatrixElement k n x 0 0 =
      (((-1) ^ k / Real.sqrt (k ! * n !) * (x ^ 2 / 2) ^ (((k : ℝ) + n) / 2) *
        Real.exp (-(x ^ 2 / 4)) * (charlier (x ^ 2 / 2) k).eval (n : ℝ) : ℝ) : ℂ) := by
  -- With `s = x/√2 > 0` one has `a = s²`, `a^{(k+n)/2} = s^{k+n}` and `α = -s`.
  set s := x / Real.sqrt 2 with hs_def
  have hs : 0 < s := div_pos hx (Real.sqrt_pos.2 two_pos)
  have hsq : x ^ 2 / 2 = s ^ 2 := by rw [hs_def, div_pow, Real.sq_sqrt zero_le_two]
  have hpow : (s ^ 2) ^ (((k : ℝ) + n) / 2) = s ^ (k + n) := by
    rw [← Real.rpow_natCast_mul hs.le, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hα (d : ℕ) : ((-x + (0 : ℝ) * I) / Real.sqrt 2 : ℂ) ^ d = (-1) ^ d * (s : ℂ) ^ d := by
    rw [← neg_one_mul, ← mul_pow, hs_def]; push_cast; ring
  have hβ (d : ℕ) : ((x + (0 : ℝ) * I) / Real.sqrt 2 : ℂ) ^ d = (s : ℂ) ^ d := by
    rw [hs_def]; push_cast; ring
  have hA : ((x ^ 2 + (0 : ℝ) ^ 2) / 2 : ℝ) = s ^ 2 := by rw [← hsq]; ring
  have hE : -((x ^ 2 + (0 : ℝ) ^ 2) / 2) / 2 = -(x ^ 2 / 4) := by ring
  -- The Charlier value in `ℂ`, and the factorials as squares of their square roots.
  have hc : (((charlier (s ^ 2) k).eval (n : ℝ) : ℝ) : ℂ) =
      (charlier ((s : ℂ) ^ 2) k).eval (n : ℂ) := by
    rw [← ofRealHom_eq_coe, ← eval_natCast_map, map_charlier, map_pow, ofRealHom_eq_coe]
  have hk := Complex.mul_self_ofReal_sqrt_natCast k !
  have hn := Complex.mul_self_ofReal_sqrt_natCast n !
  have hk0 := Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 k.factorial_pos)
  have hn0 := Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 n.factorial_pos)
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hsign (m : ℕ) : (-1 : ℂ) ^ (m * 2) = 1 := by rw [pow_mul']; norm_num
  rw [hsq, hpow, Real.sqrt_mul (Nat.cast_nonneg _)]
  rcases le_or_gt n k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hermiteMatrixElement_of_le h, hα, hE, hA, Real.sqrt_div' _ (Nat.cast_nonneg _),
      Nat.add_sub_cancel_left]
    simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_neg, ofReal_one]
    rw [hc, charlier_symm, charlier_eq_laguerre _ (pow_ne_zero 2 hs0), ← hn]
    simp only [Nat.cast_add, add_sub_cancel_left, mul_zero, zero_div, sub_zero, ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul]
    field_simp
    linear_combination (-((s : ℂ) ^ d * (s : ℂ) ^ (n * 2) *
      (laguerre (d : ℂ) n).eval ((s : ℂ) ^ 2) * (-1) ^ d)) * hsign n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [hermiteMatrixElement_of_lt h, hβ, hE, hA, Real.sqrt_div' _ (Nat.cast_nonneg _),
      Nat.add_sub_cancel_left]
    simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_neg, ofReal_one]
    rw [hc, charlier_eq_laguerre _ (pow_ne_zero 2 hs0), ← hk]
    simp only [Nat.cast_add, add_sub_cancel_left, mul_zero, zero_div, sub_zero, ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul]
    field_simp
    linear_combination (-((s : ℂ) ^ d * (s : ℂ) ^ (k * 2) *
      (laguerre (d : ℂ) k).eval ((s : ℂ) ^ 2))) * hsign k

end TauCeti
