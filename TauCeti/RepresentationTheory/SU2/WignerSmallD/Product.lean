/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Addition

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# The product formula for Legendre polynomials

Integrating the Legendre addition theorem over the free angle `α ∈ [0, π]` leaves only the
zero-weight term, which gives the product formula
`P_l(cos θ₁) P_l(cos θ₂) = π⁻¹ ∫_0^π P_l(cos θ₁ cos θ₂ - sin θ₁ sin θ₂ cos φ) dφ`,
for all real angles. The corresponding average of the matrix elements over the maximal torus is
`TauCeti.SU2.integral_matrixElement_mul_torusExp_mul`
(`TauCeti/RepresentationTheory/SU2/MatrixElement/TorusAverage.lean`).

## Main results

* `TauCeti.SU2.legendre_product`: the product formula for Legendre polynomials.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.6.3, (10), p. 329.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (8.3.9),
  p. 292.
-/

public section

open Complex Finset Polynomial
open scoped Real

namespace TauCeti.SU2

/-- **The product formula for Legendre polynomials.** For all real angles,
`P_l(cos θ₁) P_l(cos θ₂) = π⁻¹ ∫_0^π P_l(cos θ₁ cos θ₂ - sin θ₁ sin θ₂ cos φ) dφ`. -/
theorem legendre_product (l : ℕ) (θ₁ θ₂ : ℝ) :
    (jacobi (0 : ℝ) 0 l).eval (Real.cos θ₁) * (jacobi (0 : ℝ) 0 l).eval (Real.cos θ₂) =
      π⁻¹ * ∫ φ in (0 : ℝ)..π, (jacobi (0 : ℝ) 0 l).eval
        (Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ * Real.cos φ) := by
  simp_rw [legendre_addition]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  have hterm (i : ℕ) : ∫ φ in (0 : ℝ)..π, (-1) ^ (i + l) * Real.cos (((i : ℝ) - l) * φ) *
      wignerSmallD (2 * l) i l θ₁ * wignerSmallD (2 * l) i l θ₂ =
      if i = l then π * wignerSmallD (2 * l) l l θ₁ * wignerSmallD (2 * l) l l θ₂ else 0 := by
    have hcast : ((i : ℝ) - l) = (((i : ℤ) - l : ℤ) : ℝ) := by push_cast; ring
    simp only [mul_assoc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, hcast, integral_cos_int_mul, sub_eq_zero,
      Nat.cast_inj]
    split_ifs with h
    · subst h
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp
  have hl : l ∈ range (2 * l + 1) := mem_range.2 (by omega)
  rw [sum_congr rfl fun i _ ↦ hterm i, sum_ite_eq' _ _ _, ite_eq_left hl,
    wignerSmallD_two_mul_self, wignerSmallD_two_mul_self, mul_assoc,
    inv_mul_cancel_left₀ Real.pi_ne_zero]

end TauCeti.SU2
