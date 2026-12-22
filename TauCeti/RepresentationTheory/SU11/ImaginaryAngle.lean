/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU11.Euler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The imaginary middle Euler angle

At imaginary angle `β = it`, the matrix formula for the middle Euler factor of `SU(2)`
gives a one-parameter subgroup of `SU(1,1)`. Its upper-right entry is `i sinh(t/2)`.
Consequently an Euler product with this middle factor has the ordinary real boost
coordinates `(α + π/2, t, γ - π/2)`.

The middle factor uses Edmonds, *Angular Momentum in Quantum Mechanics*, (4.1.13).
The real boost convention is that of Vilenkin and Klimyk, *Representation of Lie Groups
and Special Functions*, vol. 1, §6.1.1.
-/

public section

open Real

namespace TauCeti.SU11

/-- The boost in the imaginary off-diagonal direction, obtained by rotating the real boost. -/
noncomputable def boostY (t : ℝ) : SU11 := euler (π / 2) t (-(π / 2))

/-- Express the imaginary boost as a real boost between opposite quarter turns. -/
theorem boostY_eq_euler (t : ℝ) : boostY t = euler (π / 2) t (-(π / 2)) := (rfl)

@[simp]
theorem entryA_boostY (t : ℝ) : (boostY t).entryA = (cosh (t / 2) : ℂ) := by
  simp [boostY_eq_euler]

@[simp]
theorem entryB_boostY (t : ℝ) : (boostY t).entryB = (sinh (t / 2) : ℂ) * Complex.I := by
  rw [boostY_eq_euler, entryB_euler]
  simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

/-- The matrix of the boost is Edmonds's middle Euler factor evaluated at `β = it`. -/
theorem coe_boostY (t : ℝ) :
    ((boostY t).val : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.cos ((t : ℂ) * Complex.I / 2), Complex.sin ((t : ℂ) * Complex.I / 2);
        -Complex.sin ((t : ℂ) * Complex.I / 2), Complex.cos ((t : ℂ) * Complex.I / 2)] := by
  rw [coe_eq_matrix, entryA_boostY, entryB_boostY, mul_div_right_comm]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg]
  simp only [Complex.cos_mul_I, Complex.sin_mul_I, Complex.ofReal_cosh, Complex.ofReal_sinh,
    Complex.ofReal_div, Complex.ofReal_ofNat]

/-- Replacing the middle Euler factor by the imaginary boost shifts the two rotation angles
by opposite quarter turns. -/
theorem rotation_mul_boostY_mul_rotation (α t γ : ℝ) :
    rotation α * boostY t * rotation γ = euler (α + π / 2) t (γ - π / 2) := by
  rw [boostY_eq_euler, euler_def, euler_def, sub_eq_neg_add, rotation_add, rotation_add]
  simp only [mul_assoc]

@[simp]
theorem boostY_zero : boostY 0 = 1 := by ext <;> simp

/-- The imaginary and real boost subgroups meet only at the identity. -/
@[simp]
theorem boostY_eq_boost_iff {s t : ℝ} : boostY s = boost t ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    have hb := congrArg entryB h
    rw [entryB_boostY, entryB_boost] at hb
    have him := congrArg Complex.im hb
    have hre := (congrArg Complex.re hb).symm
    simp only [Complex.mul_I_im, Complex.mul_I_re, Complex.ofReal_im, Complex.ofReal_re,
      neg_zero, sinh_eq_zero, div_eq_zero_iff] at him hre
    exact ⟨by simpa using him, by simpa using hre⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Rapidity adds under multiplication of the imaginary boosts. -/
theorem boostY_add (s t : ℝ) : boostY (s + t) = boostY s * boostY t := by
  have h (x : SU11) : rotation (-(π / 2)) * (rotation (π / 2) * x) = x := by
    rw [← mul_assoc, ← rotation_add, neg_add_cancel, rotation_zero, one_mul]
  simp [boostY_eq_euler, euler_def, boost_add, h, mul_assoc]

/-- The imaginary boosts depend continuously on rapidity. -/
@[fun_prop]
theorem continuous_boostY : Continuous boostY := by
  unfold boostY
  simp only [euler_def]
  fun_prop

end TauCeti.SU11
