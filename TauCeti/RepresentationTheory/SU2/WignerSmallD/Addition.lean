/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Jacobi

/-!
# Addition theorems for Wigner's small `d`-functions

The group law of the matrix elements of `SU(2)`, read in Euler angles, gives addition theorems.
Suppose that the product of two Euler elements is again written in Euler angles,

`eulerMiddle β₁ * euler α₂ β₂ 0 = euler α β γ`.

* Comparing the moduli of the top-left entries gives the angle of the product,
  `cos β = cos β₁ cos β₂ - sin β₁ sin β₂ cos α₂`, the spherical law of cosines.
* Applying the matrix elements of spin `j = d / 2` to both sides gives the addition theorem for
  `d^j`: `e^{i(m'α + mγ)} d^j_{m'm}(β) = ∑_μ e^{iμα₂} d^j_{m'μ}(β₁) d^j_{μm}(β₂)`.
* At integral spin `l` and `m' = m = 0` the phases on the left drop out and
  `d^l_{00}(β) = P_l(cos β)`, which gives the addition theorem for Legendre polynomials,
  `P_l(cos β₁ cos β₂ - sin β₁ sin β₂ cos α) = ∑_m (-1)^m cos(mα) d^l_{m0}(β₁) d^l_{m0}(β₂)`,
  for all real angles, since every element of `SU(2)` has Euler angles.

## Main results

* `TauCeti.SU2.normSq_euler_apply_zero_zero`, `TauCeti.SU2.cos_eq_two_mul_normSq_euler_sub_one`:
  the top-left entry of `euler α β γ` has modulus `|cos(β/2)|`, so that
  `cos β = 2 |g₀₀|² - 1`.
* `TauCeti.SU2.cos_of_euler_mul`: the angle of a product.
* `TauCeti.SU2.wignerSmallD_addition`: the addition theorem for `d^j`.
* `TauCeti.SU2.legendre_addition`: the addition theorem for Legendre polynomials.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series 42, AMS, 1980, §2, p. 7.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.6.1, p. 326, and §6.6.2, p. 327 (in their convention).
* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.6.6), p. 63.
-/

public section

open Complex Finset Polynomial
open scoped Real

namespace TauCeti.SU2

/-- The squared modulus of the top-left entry of `euler α β γ` is `cos² (β / 2)`. -/
theorem normSq_euler_apply_zero_zero (α β γ : ℝ) :
    normSq ((euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = Real.cos (β / 2) ^ 2 := by
  have he : I * ((α + γ) / 2) = ((α + γ) / 2 : ℝ) * I := by
    push_cast
    ring
  rw [coe_euler, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_zero, normSq_mul,
    normSq_ofReal, he, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, mul_one, sq]

/-- The middle Euler angle from the top-left entry: `cos β = 2 |g₀₀|² - 1` for
`g = euler α β γ`. -/
theorem cos_eq_two_mul_normSq_euler_sub_one (α β γ : ℝ) :
    Real.cos β = 2 * normSq ((euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0) - 1 := by
  rw [normSq_euler_apply_zero_zero, ← Real.cos_two_mul, mul_div_cancel₀ β two_ne_zero]

/-- The squared modulus of the top-left entry of `eulerMiddle β₁ * euler α₂ β₂ γ₂` is
`(1 + cos β₁ cos β₂ - sin β₁ sin β₂ cos α₂) / 2`. -/
theorem normSq_eulerMiddle_mul_euler_apply_zero_zero (β₁ α₂ β₂ γ₂ : ℝ) :
    normSq (((eulerMiddle β₁ * euler α₂ β₂ γ₂ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) =
      (1 + Real.cos β₁ * Real.cos β₂ - Real.sin β₁ * Real.sin β₂ * Real.cos α₂) / 2 := by
  -- The entry is a phase times `(c₁ c₂ - s₁ s₂) C + i (c₁ c₂ + s₁ s₂) S`, where `c`, `s`, `C`
  -- and `S` are the cosines and sines of `β₁ / 2`, `β₂ / 2` and `α₂ / 2`.
  have hentry : ((eulerMiddle β₁ * euler α₂ β₂ γ₂ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      exp ((γ₂ / 2 : ℝ) * I) *
        (((Real.cos (β₁ / 2) * Real.cos (β₂ / 2) - Real.sin (β₁ / 2) * Real.sin (β₂ / 2)) *
            Real.cos (α₂ / 2) : ℝ) +
          ((Real.cos (β₁ / 2) * Real.cos (β₂ / 2) + Real.sin (β₁ / 2) * Real.sin (β₂ / 2)) *
            Real.sin (α₂ / 2) : ℝ) * I) := by
    have h₁ : exp (I * ((α₂ + γ₂) / 2)) = exp ((γ₂ / 2 : ℝ) * I) *
        ((Real.cos (α₂ / 2) : ℂ) + (Real.sin (α₂ / 2) : ℂ) * I) := by
      rw [ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_add]
      congr 1
      push_cast
      ring
    have h₂ : exp (-(I * ((α₂ - γ₂) / 2))) = exp ((γ₂ / 2 : ℝ) * I) *
        ((Real.cos (α₂ / 2) : ℂ) - (Real.sin (α₂ / 2) : ℂ) * I) := by
      have hneg (x : ℂ) : Complex.cos x - Complex.sin x * I =
          Complex.cos (-x) + Complex.sin (-x) * I := by
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [ofReal_cos, ofReal_sin, hneg, ← exp_mul_I, ← exp_add]
      congr 1
      push_cast
      ring
    rw [Submonoid.coe_mul, coe_eulerMiddle, coe_euler, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, h₂, ofReal_mul,
      ofReal_add, ofReal_sub]
    ring
  have h₁ := Real.cos_sq_add_sin_sq (β₁ / 2)
  have h₂ := Real.cos_sq_add_sin_sq (β₂ / 2)
  have h₃ := Real.cos_sq_add_sin_sq (α₂ / 2)
  rw [hentry, normSq_mul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, one_mul,
    normSq_add_mul_I, ← mul_div_cancel₀ β₁ two_ne_zero, ← mul_div_cancel₀ β₂ two_ne_zero,
    ← mul_div_cancel₀ α₂ two_ne_zero, Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul,
    Real.sin_two_mul, Real.sin_two_mul]
  simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  linear_combination
    (Real.cos (β₁ / 2) ^ 2 * Real.cos (β₂ / 2) ^ 2 + Real.sin (β₁ / 2) ^ 2 * Real.sin (β₂ / 2) ^ 2 +
        2 * Real.cos (β₁ / 2) * Real.cos (β₂ / 2) * Real.sin (β₁ / 2) * Real.sin (β₂ / 2)) * h₃ +
      Real.sin (β₂ / 2) ^ 2 * h₁ + (1 - Real.cos (β₁ / 2) ^ 2) * h₂

/-- **The angle of a product.** If `eulerMiddle β₁ * euler α₂ β₂ 0 = euler α β γ`, then
`cos β = cos β₁ cos β₂ - sin β₁ sin β₂ cos α₂` (Dieudonné, §2). -/
theorem cos_of_euler_mul {β₁ α₂ β₂ α β γ : ℝ}
    (h : eulerMiddle β₁ * euler α₂ β₂ 0 = euler α β γ) :
    Real.cos β = Real.cos β₁ * Real.cos β₂ - Real.sin β₁ * Real.sin β₂ * Real.cos α₂ := by
  rw [cos_eq_two_mul_normSq_euler_sub_one α β γ, ← h,
    normSq_eulerMiddle_mul_euler_apply_zero_zero]
  ring

/-- **The addition theorem for `d^j`.** If `eulerMiddle β₁ * euler α₂ β₂ 0 = euler α β γ`,
then `e^{i(m'α + mγ)} d^j_{m'm}(β) = ∑_μ e^{iμα₂} d^j_{m'μ}(β₁) d^j_{μm}(β₂)`, with `d = 2j`,
`m' = i - d / 2`, `m = k - d / 2` and `μ` running over the weights `μ - d / 2`
(Vilenkin–Klimyk, §6.6.1, in their convention). -/
theorem wignerSmallD_addition (d : ℕ) (i k : Fin (d + 1)) {β₁ α₂ β₂ α β γ : ℝ}
    (h : eulerMiddle β₁ * euler α₂ β₂ 0 = euler α β γ) :
    exp (I * (magneticWeight d i * α + magneticWeight d k * γ)) * wignerSmallD d i k β =
      ∑ μ : Fin (d + 1), exp (I * (magneticWeight d μ * α₂)) *
        wignerSmallD d i μ β₁ * wignerSmallD d μ k β₂ := by
  have hmul := matrixElement_mul d i k (eulerMiddle β₁) (euler α₂ β₂ 0)
  rw [h, matrixElement_euler] at hmul
  rw [mul_add, exp_add, mul_right_comm, hmul]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [matrixElement_eulerMiddle, matrixElement_euler, ofReal_zero, mul_zero, mul_zero, exp_zero,
    mul_one]
  ring

/-- The real part of the `μ`-th term of the addition theorem for `d^l` at `m' = m = 0`. -/
private theorem re_exp_mul_wignerSmallD_mul (l μ : ℕ) (β₁ β₂ α : ℝ) :
    (exp (I * (magneticWeight (2 * l) μ * α)) * wignerSmallD (2 * l) l μ β₁ *
        wignerSmallD (2 * l) μ l β₂).re =
      (-1) ^ (μ + l) * Real.cos (((μ : ℝ) - l) * α) * wignerSmallD (2 * l) μ l β₁ *
        wignerSmallD (2 * l) μ l β₂ := by
  have hx : I * (magneticWeight (2 * l) μ * α) = ((((μ : ℝ) - l) * α : ℝ) : ℂ) * I := by
    rw [magneticWeight_def]
    push_cast
    ring
  rw [hx, mul_assoc, ← ofReal_mul, re_mul_ofReal, exp_ofReal_mul_I_re,
    wignerSmallD_swap (2 * l) l μ β₁, add_comm l μ]
  ring

/-- **The addition theorem for Legendre polynomials.** For all real angles,
`P_l(cos β₁ cos β₂ - sin β₁ sin β₂ cos α) = ∑_m (-1)^m cos(mα) d^l_{m0}(β₁) d^l_{m0}(β₂)`,
where `m = i - l` runs from `-l` to `l` and `d^l_{m0} = wignerSmallD (2 * l) i l`
(Vilenkin–Klimyk, §6.6.2; Edmonds (4.6.6) is the form with `α + π`). -/
theorem legendre_addition (l : ℕ) (β₁ β₂ α : ℝ) :
    (jacobi (0 : ℝ) 0 l).eval
        (Real.cos β₁ * Real.cos β₂ - Real.sin β₁ * Real.sin β₂ * Real.cos α) =
      ∑ i ∈ Finset.range (2 * l + 1), (-1) ^ (i + l) * Real.cos (((i : ℝ) - l) * α) *
        wignerSmallD (2 * l) i l β₁ * wignerSmallD (2 * l) i l β₂ := by
  -- Euler angles of the product `eulerMiddle β₁ * euler α β₂ 0`.
  obtain ⟨α', β, γ', -, -, -, h⟩ := exists_euler_eq (eulerMiddle β₁ * euler α β₂ 0)
  have h0 : magneticWeight (2 * l) l = 0 := by
    rw [magneticWeight_def]
    push_cast
    ring
  have hadd := congrArg re
    (wignerSmallD_addition (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ h.symm)
  rw [h0, ofReal_zero, zero_mul, zero_mul, add_zero, mul_zero, exp_zero, one_mul, ofReal_re,
    wignerSmallD_two_mul_self, cos_of_euler_mul h.symm, re_sum] at hadd
  rw [hadd, ← Fin.sum_univ_eq_sum_range
    (fun i ↦ (-1) ^ (i + l) * Real.cos (((i : ℝ) - l) * α) * wignerSmallD (2 * l) i l β₁ *
      wignerSmallD (2 * l) i l β₂)]
  exact sum_congr rfl fun μ _ ↦ re_exp_mul_wignerSmallD_mul l μ β₁ β₂ α

end TauCeti.SU2
