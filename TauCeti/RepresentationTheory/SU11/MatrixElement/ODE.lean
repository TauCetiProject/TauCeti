/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.DifferentialEquation
public import TauCeti.RepresentationTheory.SU11.MatrixElement.Basic

/-!
# The second-order equation of the principal-series matrix elements of `SU(1,1)`

For the principal series `T = TauCeti.SU11.principalSeries τ e` of `SU(1,1)` and the trigonometric
basis `e^{inθ}` of `L²` of the circle, with weights `m' = n' - e/2` and `m = n - e/2`, the matrix
element `P(t) = D_{m'm}(b_t) = ⟪e_{n'}, T(b_t) e_n⟫` on the boosts `b_t` is real analytic
(`ContDiff ℝ ω`), and for `t ≠ 0` it satisfies

`P'' + coth t · P' - (m'² + m² - 2m'm cosh t)/sinh² t · P = τ(τ + 1) P`

[VK, §6.7.5 (4)–(8), p. 342]. The constant `τ(τ + 1)` is the eigenvalue of the Casimir operator on
the principal series of degree `τ`.

The matrix element is `𝔓^τ_{m'm}(cosh t)` (`TauCeti.SU11.principalSeries_matrixElement_boost`),
whose analyticity in `t` is `TauCeti.SU11.contDiff_boostMatrixElement_radius` and whose equation,
cleared of `sinh² t`, is `TauCeti.SU11.boostMatrixElement_ode`.

## Main results

* `TauCeti.SU11.principalSeries_matrixElement_ode`: real analyticity of `t ↦ D_{m'm}(b_t)` and
  its second-order differential equation for `t ≠ 0`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.7.5 (4)–(8), p. 342.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.4,
  Theorem 5.4.2, p. 227.
-/

public section

open Complex ContRepresentation
open scoped Real ContDiff

namespace TauCeti.SU11

local instance matrixElementODETwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **The second-order equation of the matrix elements** [VK, §6.7.5 (4)–(8), p. 342]. The matrix
element `P(t) = D_{m'm}(b_t) = ⟪e_{n'}, T(b_t) e_n⟫` of the principal series
`T = TauCeti.SU11.principalSeries τ e`, with `e_n = e^{inθ}`, `m' = n' - e/2` and `m = n - e/2`,
is real analytic, and for every `t ≠ 0`
`P'' + coth t · P' - (m'² + m² - 2m'm cosh t)/sinh² t · P = τ(τ + 1) P`. -/
theorem principalSeries_matrixElement_ode (τ : ℂ) (e : Fin 2) (n' n : ℤ) :
    let P : ℝ → ℂ := fun t =>
      matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n (boost t)
    let m' : ℂ := (n' : ℂ) - (e : ℂ) / 2
    let m : ℂ := (n : ℂ) - (e : ℂ) / 2
    ContDiff ℝ ω P ∧ ∀ t : ℝ, t ≠ 0 →
      deriv (deriv P) t + ((Real.cosh t / Real.sinh t : ℝ) : ℂ) * deriv P t -
          (m' ^ 2 + m ^ 2 - 2 * m' * m * (Real.cosh t : ℂ)) / ((Real.sinh t : ℂ) ^ 2) * P t =
        τ * (τ + 1) * P t := by
  intro P m' m
  set r : ℝ := n - (e : ℕ) / 2
  -- `P` is the boost matrix element `𝔓^τ_{r + k, r}` with `k = n' - n`
  have hP : P = fun s ↦ boostMatrixElement τ (r + (n' - n : ℤ)) r s := by
    funext s
    simp only [P, principalSeries_matrixElement_boost, r]
    congr 1
    push_cast
    ring
  have hm' : m' = ((r + (n' - n : ℤ) : ℝ) : ℂ) := by
    simp only [m', r]
    push_cast
    ring
  have hm : m = (r : ℂ) := by
    simp only [m, r]
    push_cast
    ring
  refine ⟨hP ▸ contDiff_boostMatrixElement_radius _ _ _, fun t ht ↦ ?_⟩
  have h := boostMatrixElement_ode τ r (n' - n) t
  rw [Function.iterate_succ_apply', Function.iterate_one] at h
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr ht)
  rw [hP, hm', hm]
  push_cast at h hs ⊢
  field_simp
  linear_combination h

end TauCeti.SU11
