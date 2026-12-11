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
using `TauCeti.hermiteMatrixElement` and `Polynomial.charlier_eq_laguerre`.
-/

public section

open Complex Polynomial
open scoped Nat

namespace TauCeti

-- The common normalized Charlier factor in both Laguerre branches.
private theorem charlier_normalized_eval (s : ℂ) (hs : s ≠ 0) (m d : ℕ) :
    (-1) ^ m / ((Real.sqrt (m ! : ℝ) : ℂ) * Real.sqrt ((m + d)! : ℝ)) *
        s ^ (m + (m + d)) * (charlier (s ^ 2) m).eval ((m + d : ℕ) : ℂ) =
      (Real.sqrt (m ! : ℝ) : ℂ) / Real.sqrt ((m + d)! : ℝ) * s ^ d *
        (laguerre (d : ℂ) m).eval (s ^ 2) := by
  have hm0 := Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 m.factorial_pos)
  have hmd0 := Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 (m + d).factorial_pos)
  rw [charlier_eq_laguerre _ (pow_ne_zero 2 hs), Nat.cast_add, add_sub_cancel_left,
    ← Complex.mul_self_ofReal_sqrt_natCast m !]
  -- The two factors of `(-1)^m` cancel since `(-1)^(2*m) = 1`.
  have hsign : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  simp only [pow_add]
  field_simp
  ring_nf at hsign ⊢
  simp [hsign]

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
  have hc : (((charlier (s ^ 2) k).eval (n : ℝ) : ℝ) : ℂ) =
      (charlier ((s : ℂ) ^ 2) k).eval (n : ℂ) := by
    rw [← ofRealHom_eq_coe, ← eval_natCast_map, map_charlier, map_pow, ofRealHom_eq_coe]
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  rw [hsq, hpow, Real.sqrt_mul (Nat.cast_nonneg _)]
  rcases le_or_gt n k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hermiteMatrixElement_of_le h, hα, hE, hA, Real.sqrt_div' _ (Nat.cast_nonneg _),
      Nat.add_sub_cancel_left]
    simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_neg, ofReal_one]
    rw [hc, charlier_symm]
    simp only [Nat.cast_add, add_sub_cancel_left, mul_zero, zero_div, sub_zero, ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul]
    rw [pow_add]
    calc
      _ = (-1) ^ d * (Real.exp (-(x ^ 2 / 4)) : ℂ) *
          ((-1) ^ n / ((Real.sqrt (n ! : ℝ) : ℂ) * Real.sqrt ((n + d)! : ℝ)) *
            (s : ℂ) ^ (n + (n + d)) * (charlier ((s : ℂ) ^ 2) n).eval ((n + d : ℕ) : ℂ)) := by
        rw [charlier_normalized_eval _ hs0]; ring
      _ = _ := by push_cast; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [hermiteMatrixElement_of_lt h, hβ, hE, hA, Real.sqrt_div' _ (Nat.cast_nonneg _),
      Nat.add_sub_cancel_left]
    simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_neg, ofReal_one]
    rw [hc]
    simp only [Nat.cast_add, add_sub_cancel_left, mul_zero, zero_div, sub_zero, ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul]
    calc
      _ = (Real.exp (-(x ^ 2 / 4)) : ℂ) *
          ((-1) ^ k / ((Real.sqrt (k ! : ℝ) : ℂ) * Real.sqrt ((k + d)! : ℝ)) *
            (s : ℂ) ^ (k + (k + d)) * (charlier ((s : ℂ) ^ 2) k).eval ((k + d : ℕ) : ℂ)) := by
        rw [charlier_normalized_eval _ hs0]
      _ = _ := by push_cast; ring

end TauCeti
