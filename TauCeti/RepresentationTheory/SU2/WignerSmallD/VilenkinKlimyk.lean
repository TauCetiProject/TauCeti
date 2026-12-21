/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic

import TauCeti.Analysis.Complex.IPow

/-!
# Matrix elements of `SU(2)` in the Euler angles of Vilenkin and Klimyk

This file computes the matrix elements `D^j_{m'm}` of `SU(2)` at the Euler element of Vilenkin
and Klimyk. That element and its conversion to Edmonds's Euler angles are in
`TauCeti.RepresentationTheory.SU2.Euler`: `TauCeti.SU2.eulerX φ θ ψ = g_φ a_θ g_ψ`, with
`g_φ = diag(e^{iφ/2}, e^{-iφ/2})` and `a_θ = [[cos(θ/2), i sin(θ/2)], [i sin(θ/2), cos(θ/2)]]`,
is the spin-one-half value of `exp(iφJ_z) exp(iθJ_x) exp(iψJ_z)`. Edmonds's Euler element
`TauCeti.SU2.euler` has instead the middle factor `b_θ = TauCeti.SU2.eulerMiddle θ`,
`b_θ = [[cos(θ/2), sin(θ/2)], [-sin(θ/2), cos(θ/2)]]`. As `a_θ = g_{π/2} b_θ g_{-π/2}`, the two
parametrizations differ by a quarter turn of the outer angles,
`eulerX φ θ ψ = euler (φ + π/2) θ (ψ - π/2)` (`TauCeti.SU2.eulerX_eq_euler`). The matrix elements
in the angles of Vilenkin and Klimyk are therefore

`D^j_{m'm}(eulerX φ θ ψ) = i^{m - m'} e^{i(m'φ + mψ)} d^j_{-m',-m}(θ)`

for all real angles. Vilenkin and Klimyk order the weight vectors oppositely. With
`t^j_{mn} = D^j_{-m,-n}` the identity reads, for all real angles,

`t^j_{mn}(eulerX φ θ ψ) = i^{m - n} e^{-i(mφ + nψ)} d^j_{mn}(θ)`,

and for `0 ≤ θ ≤ π`, where `θ` is determined by `cos θ` and their function is
`P^j_{mn}(cos θ) = d^j_{mn}(θ)`, it is their formula

`t^j_{mn}(eulerX φ θ ψ) = i^{m - n} e^{-i(mφ + nψ)} P^j_{mn}(cos θ)`.

The factor `i^{m - n}` is kept outside `P^j_{mn}`, which is therefore real.

## Main results

* `TauCeti.SU2.matrixElement_eulerX`: the matrix elements in these angles, and
  `TauCeti.SU2.matrixElement_eulerMiddleX`, those of the middle factor.
* `TauCeti.SU2.matrixElement_rev_eulerX`: the same formula with Vilenkin and Klimyk's indices.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.1.1, p. 269, and §6.3.3, p. 285, (4)–(5).
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of
  Mathematical Sciences 59, Springer, 1995, p. 178, (19).
* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957, §4.1.
-/

public section

open Complex
open scoped Real

namespace TauCeti.SU2

/-- **The matrix elements in the Euler angles of Vilenkin and Klimyk.** The matrix elements of
spin `j = d / 2` are `D_{m'm}(eulerX φ θ ψ) = i^{m - m'} e^{i(m'φ + mψ)} d_{-m',-m}(θ)`,
with `m' = i - d / 2`, `m = k - d / 2`, so that `m - m' = k - i`. -/
@[simp]
theorem matrixElement_eulerX (d : ℕ) (i k : Fin (d + 1)) (φ θ ψ : ℝ) :
    matrixElement d i k (eulerX φ θ ψ) =
      I ^ ((k : ℤ) - i) * exp (I * (magneticWeight d i * φ + magneticWeight d k * ψ)) *
        wignerSmallD d (d - i) (d - k) θ := by
  have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
  have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
  -- the quarter turns of the outer angles contribute `i^{m' - m}`
  have hphase : exp (I * (magneticWeight d i * (φ + π / 2 : ℝ))) *
      exp (I * (magneticWeight d k * (ψ - π / 2 : ℝ))) =
        I ^ ((i : ℤ) - k) * exp (I * (magneticWeight d i * φ + magneticWeight d k * ψ)) := by
    have hI : I ^ ((i : ℤ) - k) = exp (((i : ℤ) - k : ℤ) * (π / 2 * I)) := by
      rw [exp_intCast_mul, exp_pi_div_two_mul_I]
    rw [hI, ← exp_add, ← exp_add, magneticWeight_def, magneticWeight_def]
    congr 1
    push_cast
    ring
  -- the reflection of the weights contributes `(-1)^{m' - m}`
  -- the reflection of the weights contributes `(-1)^{m' - m}`, and
  -- `i^{m' - m} (-1)^{m' - m} = i^{m - m'}`
  rw [eulerX_eq_euler, matrixElement_euler, wignerSmallD_reflect d i k hi hk,
    ← I_zpow_sub_mul_neg_one_pow i k]
  push_cast at hphase ⊢
  linear_combination (-1 : ℂ) ^ ((i : ℕ) + k) * (wignerSmallD d (d - i) (d - k) θ : ℂ) * hphase

/-- The matrix elements at `eulerMiddleX θ = exp(iθJ_x)`: `D_{m'm} = i^{m - m'} d_{-m',-m}(θ)`. -/
@[simp]
theorem matrixElement_eulerMiddleX (d : ℕ) (i k : Fin (d + 1)) (θ : ℝ) :
    matrixElement d i k (eulerMiddleX θ) =
      I ^ ((k : ℤ) - i) * wignerSmallD d (d - i) (d - k) θ := by
  rw [← eulerX_zero_outer, matrixElement_eulerX]
  simp

/-- **The matrix elements in Vilenkin and Klimyk's indices.** At the reversed indices, with
`m = i - d / 2` and `n = k - d / 2`,
`D_{-m,-n}(eulerX φ θ ψ) = i^{m - n} e^{-i(mφ + nψ)} d_{mn}(θ)` for all real angles, where
`m - n = i - k`. For `0 ≤ θ ≤ π` this is their formula for `t_{mn} = D_{-m,-n}`, with
`P_{mn}(cos θ) = d_{mn}(θ)`. -/
theorem matrixElement_rev_eulerX (d : ℕ) (i k : Fin (d + 1)) (φ θ ψ : ℝ) :
    matrixElement d i.rev k.rev (eulerX φ θ ψ) =
      I ^ ((i : ℤ) - k) * exp (-(I * (magneticWeight d i * φ + magneticWeight d k * ψ))) *
        wignerSmallD d i k θ := by
  have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
  have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
  have hrev (j : Fin (d + 1)) : (j.rev : ℕ) = d - j := by rw [Fin.val_rev]; omega
  have hcast {j : ℕ} (hj : j ≤ d) : ((d - j : ℕ) : ℤ) = d - j := by omega
  rw [matrixElement_eulerX, hrev, hrev, magneticWeight_reflect hi, magneticWeight_reflect hk,
    hcast hi, hcast hk, Nat.sub_sub_self hi, Nat.sub_sub_self hk, sub_sub_sub_cancel_left]
  congr 3
  push_cast
  ring

end TauCeti.SU2
