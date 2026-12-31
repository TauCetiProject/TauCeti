/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic

import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic

/-!
# The average of the matrix elements over the maximal torus

Averaging the group law of the matrix elements over the maximal torus gives the functional
equation of the matrix elements of integral spin `l`:
`(2π)⁻¹ ∫_0^{2π} D^l_{m'm}(g · torusExp t · h) dt = D^l_{m'0}(g) D^l_{0m}(h)`, since
`torusExp t` acts on the weight vector of `μ` by `e^{2iμt}`, whose average vanishes for
`μ ≠ 0`. At `m' = m = 0` this is the functional equation of the zonal function `D^l_{00}`.

## Main results

* `TauCeti.SU2.integral_matrixElement_mul_torusExp_mul`: the functional equation.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.6.3, (10), p. 329.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (8.3.9),
  p. 292.
-/

public section

open Complex Finset
open scoped Real

namespace TauCeti.SU2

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
