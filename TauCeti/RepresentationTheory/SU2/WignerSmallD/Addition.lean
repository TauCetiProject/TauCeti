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
  rw [matrixElement_eulerMiddle, matrixElement_euler]
  simp only [ofReal_zero, mul_zero, exp_zero, mul_one]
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
  simp only [h0, ofReal_zero, zero_mul, add_zero, mul_zero, exp_zero, one_mul, ofReal_re] at hadd
  rw [wignerSmallD_two_mul_self, cos_of_euler_mul h.symm, re_sum] at hadd
  rw [hadd, ← Fin.sum_univ_eq_sum_range
    (fun i ↦ (-1) ^ (i + l) * Real.cos (((i : ℝ) - l) * α) * wignerSmallD (2 * l) i l β₁ *
      wignerSmallD (2 * l) i l β₂)]
  exact sum_congr rfl fun μ _ ↦ re_exp_mul_wignerSmallD_mul l μ β₁ β₂ α

end TauCeti.SU2
