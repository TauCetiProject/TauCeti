/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Addition

import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# The product formula for Legendre polynomials

Averaging the addition theorems over the free angle leaves only the zero-weight terms.

* Integrating the Legendre addition theorem over `α ∈ [0, π]` gives the product formula
  `P_l(cos θ₁) P_l(cos θ₂) = π⁻¹ ∫_0^π P_l(cos θ₁ cos θ₂ - sin θ₁ sin θ₂ cos φ) dφ`,
  for all real angles.
* Averaging the group law over the maximal torus gives the functional equation of the matrix
  elements of integral spin `l`:
  `(2π)⁻¹ ∫_0^{2π} D^l_{m'm}(g · torusExp t · h) dt = D^l_{m'0}(g) D^l_{0m}(h)`, since
  `torusExp t` acts on the weight vector of `μ` by `e^{2iμt}`, whose average vanishes for
  `μ ≠ 0`. At `m' = m = 0` this is the functional equation of the zonal function `D^l_{00}`.

## Main results

* `TauCeti.SU2.legendre_product`: the product formula for Legendre polynomials.
* `TauCeti.SU2.integral_matrixElement_mul_torusExp_mul`: the functional equation.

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

/-- **The functional equation of the matrix elements of integral spin.** For spin `l`, the
average over the maximal torus of `D^l_{m'm}(g · torusExp t · h)` is `D^l_{m'0}(g) D^l_{0m}(h)`,
where `m' = i - l`, `m = j - l` and the weight `0` is the index `l`. -/
theorem integral_matrixElement_mul_torusExp_mul (l : ℕ) (i j : Fin (2 * l + 1)) (g h : SU2) :
    ((2 * π)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(2 * π), matrixElement (2 * l) i j (g * torusExp t * h) =
      matrixElement (2 * l) i ⟨l, by omega⟩ g * matrixElement (2 * l) ⟨l, by omega⟩ j h := by
  -- `torusExp t` acts on the `k`-th weight vector by `e^{i w_k t}`, with the integer weight `w_k`.
  have hD (t : ℝ) : matrixElement (2 * l) i j (g * torusExp t * h) =
      ∑ k, matrixElement (2 * l) i k g *
        (exp ((weight (2 * l) k : ℂ) * t * I) * matrixElement (2 * l) k j h) := by
    rw [mul_assoc, matrixElement_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    have hw : (2 * (magneticWeight (2 * l) k : ℂ)) = weight (2 * l) k := by
      exact_mod_cast two_mul_magneticWeight (2 * l) k
    simp [matrixElement_mul, matrixElement_torusExp, hw]
  have hint (k : Fin (2 * l + 1)) : ∫ t in (0 : ℝ)..(2 * π), exp ((weight (2 * l) k : ℂ) * t * I) =
      if k = ⟨l, by omega⟩ then 2 * (π : ℂ) else 0 := by
    have hk : weight (2 * l) k = 0 ↔ k = ⟨l, by omega⟩ := by
      rw [weight_def, Fin.ext_iff]
      dsimp only -- `(⟨l, _⟩ : Fin _).val` is `l`
      omega
    simpa only [zero_add, hk] using integral_add_two_pi_cexp_intCast_mul_mul_I (weight (2 * l) k) 0
  simp_rw [hD]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hint,
    ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp

end TauCeti.SU2
