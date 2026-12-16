/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic

/-!
# The Euler angles of Vilenkin and Klimyk on `SU(2)`

Vilenkin and Klimyk parametrize `SU(2)` by

`eulerX φ θ ψ = g_φ a_θ g_ψ`, `g_φ = diag(e^{iφ/2}, e^{-iφ/2})`,
`a_θ = [[cos(θ/2), i sin(θ/2)], [i sin(θ/2), cos(θ/2)]]`,

the spin-one-half value of `exp(iφJ_z) exp(iθJ_x) exp(iψJ_z)`, where Edmonds's Euler element
`TauCeti.SU2.euler` has `exp(iβJ_y)` as its middle factor. As `a_θ = g_{π/2} b_θ g_{-π/2}`, the
two parametrizations differ by a quarter turn of the outer angles,
`eulerX φ θ ψ = euler (φ + π/2) θ (ψ - π/2)`, and the matrix elements in the new angles are

`D^j_{m'm}(eulerX φ θ ψ) = i^{m - m'} e^{i(m'φ + mψ)} d^j_{-m',-m}(θ)`

for all real angles. Vilenkin and Klimyk order the weight vectors oppositely. With
`t^j_{mn} = D^j_{-m,-n}` and `P^j_{mn}(cos θ) = d^j_{mn}(θ)` the identity is their formula

`t^j_{mn}(eulerX φ θ ψ) = i^{m - n} e^{-i(mφ + nψ)} P^j_{mn}(cos θ)`.

The factor `i^{m - n}` is kept outside `P^j_{mn}`, which is therefore real for real `θ`.

## Main definitions

* `TauCeti.SU2.eulerX φ θ ψ`: the Euler element of Vilenkin and Klimyk.

## Main results

* `TauCeti.SU2.coe_eulerX`: the four entries of `eulerX φ θ ψ`.
* `TauCeti.SU2.eulerX_eq_euler`, `TauCeti.SU2.euler_eq_eulerX`: the conversion between the two
  conventions.
* `TauCeti.SU2.eulerX_inv`: `(eulerX φ θ ψ)⁻¹ = eulerX (-ψ) (-θ) (-φ)`.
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

/-- **The Euler element of Vilenkin and Klimyk**, `exp(iφJ_z) exp(iθJ_x) exp(iψJ_z)` at spin one
half: the middle factor is the one-parameter subgroup `eulerMiddleX` of `J_x`, where
`TauCeti.SU2.euler` has that of `J_y`. -/
noncomputable def eulerX (φ θ ψ : ℝ) : SU2 :=
  torusExp (φ / 2) * eulerMiddleX θ * torusExp (ψ / 2)

/-- The Euler element of Vilenkin and Klimyk as the product of its three factors. -/
theorem eulerX_def (φ θ ψ : ℝ) :
    eulerX φ θ ψ = torusExp (φ / 2) * eulerMiddleX θ * torusExp (ψ / 2) :=
  (rfl)

/-- **The two Euler conventions** differ by a quarter turn of the outer angles:
`eulerX φ θ ψ = euler (φ + π/2) θ (ψ - π/2)`. -/
theorem eulerX_eq_euler (φ θ ψ : ℝ) : eulerX φ θ ψ = euler (φ + π / 2) θ (ψ - π / 2) := by
  rw [eulerX_def, eulerMiddleX_eq_euler, euler_def, euler_def, add_div, sub_eq_neg_add, add_div,
    torusExp_add, torusExp_add]
  simp only [mul_assoc]

/-- The Euler element in the convention of Edmonds in terms of that of Vilenkin and Klimyk:
`euler α β γ = eulerX (α - π/2) β (γ + π/2)`. -/
theorem euler_eq_eulerX (α β γ : ℝ) : euler α β γ = eulerX (α - π / 2) β (γ + π / 2) := by
  rw [eulerX_eq_euler, sub_add_cancel, add_sub_cancel_right]

/-- The entries of `eulerX φ θ ψ`. -/
@[simp]
theorem coe_eulerX (φ θ ψ : ℝ) :
    (eulerX φ θ ψ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Real.cos (θ / 2) * exp (I * ((φ + ψ) / 2)), I * Real.sin (θ / 2) * exp (I * ((φ - ψ) / 2));
        I * Real.sin (θ / 2) * exp (-(I * ((φ - ψ) / 2))),
          Real.cos (θ / 2) * exp (-(I * ((φ + ψ) / 2)))] := by
  have hsum : I * (((φ + π / 2 : ℝ) + (ψ - π / 2 : ℝ)) / 2) = I * ((φ + ψ) / 2) := by
    push_cast
    ring
  have hdiff : I * (((φ + π / 2 : ℝ) - (ψ - π / 2 : ℝ)) / 2) =
      π / 2 * I + I * ((φ - ψ) / 2) := by
    push_cast
    ring
  have hneg : exp (-(π / 2 * I)) = -I := by rw [exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [eulerX_eq_euler, coe_euler, hsum, hdiff, neg_add, exp_add, exp_add, hneg,
    exp_pi_div_two_mul_I]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- With middle angle `0`, the Euler element is the torus element of the half-sum angle. -/
@[simp]
theorem eulerX_zero_middle (φ ψ : ℝ) : eulerX φ 0 ψ = torusExp ((φ + ψ) / 2) := by
  rw [eulerX_def, eulerMiddleX_zero, mul_one, ← torusExp_add, add_div]

/-- With the first and third angles `0`, the Euler element is the middle factor. -/
@[simp]
theorem eulerX_zero_outer (θ : ℝ) : eulerX 0 θ 0 = eulerMiddleX θ := by
  rw [eulerX_def, zero_div, torusExp_zero, one_mul, mul_one]

/-- **The inverse of an Euler element**: `(eulerX φ θ ψ)⁻¹ = eulerX (-ψ) (-θ) (-φ)`. -/
theorem eulerX_inv (φ θ ψ : ℝ) : (eulerX φ θ ψ)⁻¹ = eulerX (-ψ) (-θ) (-φ) := by
  rw [eulerX_def, eulerX_def, _root_.mul_inv_rev, _root_.mul_inv_rev, ← torusExp_neg,
    ← torusExp_neg, ← eulerMiddleX_neg, neg_div, neg_div, mul_assoc]

/-- **The conversion to the convention of Vilenkin and Klimyk.** In their Euler angles the matrix
elements of spin `j = d / 2` are `D_{m'm}(eulerX φ θ ψ) = i^{m - m'} e^{i(m'φ + mψ)} d_{-m',-m}(θ)`,
with `m' = i - d / 2`, `m = k - d / 2`, so that `m - m' = k - i`. -/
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
  have hsign : I ^ ((i : ℤ) - k) * (-1) ^ ((i : ℕ) + k) = I ^ ((k : ℤ) - i) := by
    have hexp : (i : ℤ) - k + ((2 * ((i : ℕ) + k) : ℕ) : ℤ) = k - i + ((4 * (i : ℕ) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [← I_sq, ← pow_mul, ← zpow_natCast, ← zpow_add₀ I_ne_zero, hexp, zpow_add₀ I_ne_zero,
      zpow_natCast, pow_mul, I_pow_four, one_pow, mul_one]
  rw [eulerX_eq_euler, matrixElement_euler, wignerSmallD_reflect d i k hi hk, mul_right_comm,
    hphase, ← hsign, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]
  ring

/-- The matrix elements at `eulerMiddleX θ = exp(iθJ_x)`: `D_{m'm} = i^{m - m'} d_{-m',-m}(θ)`. -/
theorem matrixElement_eulerMiddleX (d : ℕ) (i k : Fin (d + 1)) (θ : ℝ) :
    matrixElement d i k (eulerMiddleX θ) =
      I ^ ((k : ℤ) - i) * wignerSmallD d (d - i) (d - k) θ := by
  rw [← eulerX_zero_outer, matrixElement_eulerX]
  simp

/-- The magnetic quantum number of the reversed index: `d - j` has the opposite one of `j`. -/
theorem magneticWeight_sub {d j : ℕ} (hj : j ≤ d) :
    magneticWeight d (d - j) = -magneticWeight d j := by
  rw [magneticWeight_def, magneticWeight_def, Nat.cast_sub hj]
  ring

/-- **The matrix elements in Vilenkin and Klimyk's indices.** At the reversed indices, with
`m = i - d / 2` and `n = k - d / 2`,
`D_{-m,-n}(eulerX φ θ ψ) = i^{m - n} e^{-i(mφ + nψ)} d_{mn}(θ)`, where `m - n = i - k`. This is
their formula for `t_{mn} = D_{-m,-n}`, with `P_{mn}(cos θ) = d_{mn}(θ)`. -/
theorem matrixElement_rev_eulerX (d : ℕ) (i k : Fin (d + 1)) (φ θ ψ : ℝ) :
    matrixElement d i.rev k.rev (eulerX φ θ ψ) =
      I ^ ((i : ℤ) - k) * exp (-(I * (magneticWeight d i * φ + magneticWeight d k * ψ))) *
        wignerSmallD d i k θ := by
  have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
  have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
  have hrev (j : Fin (d + 1)) : (j.rev : ℕ) = d - j := by rw [Fin.val_rev]; omega
  have hcast {j : ℕ} (hj : j ≤ d) : ((d - j : ℕ) : ℤ) = d - j := by omega
  rw [matrixElement_eulerX, hrev, hrev, magneticWeight_sub hi, magneticWeight_sub hk, hcast hi,
    hcast hk, Nat.sub_sub_self hi, Nat.sub_sub_self hk, sub_sub_sub_cancel_left]
  congr 3
  push_cast
  ring

end TauCeti.SU2
