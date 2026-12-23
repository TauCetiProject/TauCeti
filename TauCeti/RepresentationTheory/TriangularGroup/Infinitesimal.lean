/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TriangularGroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

/-!
# Infinitesimal operators of the triangular group

The representations `T_χ`, `χ = (σ, ω)`, of the triangular group act on functions on the line by
`(T_χ(g) f)(x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)` (`TauCeti.triangularAction`). Along the four
one-parameter subgroups (translations, modulations, central elements and dilations) the
derivatives at the identity of `t ↦ (T_χ(g(t)) f)(x)` are the infinitesimal operators
`f'`, `σ x f`, `σ f` and `ω f + x f'` (`TauCeti.hasDerivAt_triangularAction`).

## Main results

* `TauCeti.hasDerivAt_triangularAction`: the infinitesimal operators.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §5.1.2 (2)–(3), p. 209.

Adapted from B. Braams, `lean-SFVK`, `SFVK/AffineHeisenberg/Triangular.lean`
(<https://github.com/bjbraams/lean-SFVK>).
-/

public section

open Complex

namespace TauCeti

open TriangularGroup

/-- **Infinitesimal operators.** For a function `f` differentiable at `x`, the derivatives at
`t = 0` of `t ↦ (T_χ(g(t)) f)(x)` along translations, modulations, central elements and dilations
are `f'(x)`, `σ x f(x)`, `σ f(x)` and `ω f(x) + x f'(x)`. -/
theorem hasDerivAt_triangularAction (σ ω : ℂ) (f : ℝ → ℂ) (x : ℝ) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => triangularAction σ ω (translationElement t) f x) (deriv f x) 0 ∧
    HasDerivAt (fun t => triangularAction σ ω (modulationElement t) f x) (σ * x * f x) 0 ∧
    HasDerivAt (fun t => triangularAction σ ω (centralElement t) f x) (σ * f x) 0 ∧
    HasDerivAt (fun t => triangularAction σ ω (dilation t) f x)
      (ω * f x + x * deriv f x) 0 := by
  have hexp (c : ℂ) : HasDerivAt (fun t : ℝ => exp (c * t)) c 0 := by
    simpa only [ofReal_zero, mul_zero, exp_zero, mul_one] using
      Complex.hasDerivAt_exp_mul_ofReal c 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h (t : ℝ) : triangularAction σ ω (translationElement t) f x = f (x + t) := by
      simp only [triangularAction_apply, triangularCocycle_def, translationElement_a,
        translationElement_b, translationElement_d, translationElement_τ, ofReal_zero, mul_zero,
        zero_mul, add_zero, exp_zero, Real.exp_zero, one_mul]
    have hf' : HasDerivAt f (deriv f x) (x + 0) := by
      rw [add_zero]
      exact hf.hasDerivAt
    simpa only [h] using hf'.comp_const_add x 0
  · have h (t : ℝ) :
        triangularAction σ ω (modulationElement t) f x = exp (σ * x * t) * f x := by
      simp only [triangularAction_apply, triangularCocycle_def, modulationElement_a,
        modulationElement_b, modulationElement_d, modulationElement_τ, ofReal_zero, mul_zero,
        zero_add, add_zero, Real.exp_zero, one_mul]
      congr 2
      ring
    simpa only [h] using (hexp (σ * x)).mul_const (f x)
  · have h (t : ℝ) : triangularAction σ ω (centralElement t) f x = exp (σ * t) * f x := by
      simp only [triangularAction_apply, triangularCocycle_def, centralElement_a,
        centralElement_b, centralElement_d, centralElement_τ, ofReal_zero, mul_zero, zero_mul,
        zero_add, add_zero, Real.exp_zero, one_mul]
    simpa only [h] using (hexp σ).mul_const (f x)
  · have h (t : ℝ) :
        triangularAction σ ω (dilation t) f x = exp (ω * t) * f (Real.exp t * x) := by
      simp only [triangularAction_apply, triangularCocycle_def, dilation_a, dilation_b,
        dilation_d, dilation_τ, ofReal_zero, mul_zero, zero_mul, add_zero]
    have hf' : HasDerivAt f (deriv f x) (Real.exp 0 * x) := by
      rw [Real.exp_zero, one_mul]
      exact hf.hasDerivAt
    simpa only [h, Pi.mul_def, Function.comp_apply, ofReal_zero, mul_zero, exp_zero,
      Real.exp_zero, one_mul, real_smul] using
      (hexp ω).mul (hf'.scomp (0 : ℝ) ((Real.hasDerivAt_exp 0).mul_const x))

end TauCeti
