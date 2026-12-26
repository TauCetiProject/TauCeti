/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.RepresentationTheory.SU2.Euler.Basic
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic

/-!
# The characters of `SU(2)` from the matrix elements

The diagonal matrix elements `D^j_{mm}(g)` of the unitary model of spin `j = d / 2` sum to the
character `χ_j(g)` of `Symᵈ(ℂ²)`: the unitary model is the weight-basis model transported by a
diagonal rescaling, which leaves the trace unchanged. With Tau Ceti's Chebyshev form of the
characters this gives `χ_j(g) = U_{2j}(tr g / 2)`, with `U` the Chebyshev polynomial of the second
kind, and in Euler angles `χ_j = U_{2j}(cos(β/2) cos((α + γ)/2))`, since the trace of
`euler α β γ` is `2 cos(β/2) cos((α + γ)/2)`.

## Main results

* `TauCeti.SU2.sum_matrixElement_self`: `Σ_m D^j_{mm}(g) = χ_j(g)`.
* `TauCeti.SU2.sum_matrixElement_self_eq_chebyshevU`: `Σ_m D^j_{mm}(g) = U_{2j}(tr g / 2)`.
* `TauCeti.SU2.sum_matrixElement_self_euler`:
  `Σ_m D^j_{mm}(euler α β γ) = U_{2j}(cos(β/2) cos((α + γ)/2))`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.9.2, p. 358, and §6.9.3, p. 360.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  A. A. Kirillov (ed.), *Representation Theory and Noncommutative Harmonic Analysis II*,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, §2.2, p. 179, (22).
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, Chapter 8.
-/

public section

open Polynomial
open scoped InnerProductSpace

namespace TauCeti.SU2

variable (d : ℕ)

/-- **The trace of `D^j` is the character:** the diagonal matrix elements of the unitary model of
spin `j = d / 2` sum to the character of `Symᵈ(ℂ²)`. -/
theorem sum_matrixElement_self (g : SU2) :
    ∑ i, matrixElement d i i g = (symPower d).character g := by
  rw [← symPowerCharacter_apply, ← character_symPowerModel, ContRepresentation.character_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun _ ℂ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrixElement_eq_monomialNorm_div_mul_symPowerModel_apply,
    div_self (monomialNorm_pos d i).ne', Complex.ofReal_one, one_mul]
  simp [EuclideanSpace.inner_single_left]

/-- **The characters are Chebyshev polynomials:** `Σ_m D^j_{mm}(g) = U_{2j}(tr g / 2)`, for `U`
the Chebyshev polynomial of the second kind and `d = 2j`. -/
theorem sum_matrixElement_self_eq_chebyshevU (g : SU2) :
    ∑ i, matrixElement d i i g =
      (Chebyshev.U ℂ d).eval (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2) := by
  rw [sum_matrixElement_self, character_symPower_eq_chebyshevU_eval]

/-- **The character in Euler angles:**
`Σ_m D^j_{mm}(euler α β γ) = U_{2j}(cos(β/2) cos((α + γ)/2))`, for `U` the real Chebyshev
polynomial of the second kind and `d = 2j`. -/
theorem sum_matrixElement_self_euler (α β γ : ℝ) :
    ∑ i, matrixElement d i i (euler α β γ) =
      (((Chebyshev.U ℝ d).eval (Real.cos (β / 2) * Real.cos ((α + γ) / 2)) : ℝ) : ℂ) := by
  have h : ((2 * Real.cos (β / 2) * Real.cos ((α + γ) / 2) : ℝ) : ℂ) / 2 =
      ((Real.cos (β / 2) * Real.cos ((α + γ) / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [sum_matrixElement_self_eq_chebyshevU, trace_euler, h,
    ← Chebyshev.map_U Complex.ofRealHom, ← Complex.ofRealHom_eq_coe, eval_map_apply,
    Complex.ofRealHom_eq_coe]

end TauCeti.SU2
