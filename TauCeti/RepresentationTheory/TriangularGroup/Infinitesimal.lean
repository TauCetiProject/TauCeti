/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TriangularGroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul c).cexp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hbase : HasDerivAt f (deriv f x) ((fun t : ℝ => x + t) 0) := by
      simpa using hf.hasDerivAt
    simpa [triangularCocycle_def, translationElement, add_comm, Function.comp_def] using
      hbase.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add x)
  · simpa [triangularCocycle_def, modulationElement, mul_comm, mul_left_comm] using
      (hexp (σ * x)).mul_const (f x)
  · simpa [triangularCocycle_def, centralElement] using (hexp σ).mul_const (f x)
  · have hbase : HasDerivAt f (deriv f x) (Real.exp 0 * x) := by
      simpa using hf.hasDerivAt
    have hf' := hbase.scomp (0 : ℝ) ((Real.hasDerivAt_exp 0).mul_const x)
    convert (hexp ω).mul hf' using 1
    · funext t
      simp [triangularCocycle_def, dilation]
    · simp [Complex.real_smul]

end TauCeti
