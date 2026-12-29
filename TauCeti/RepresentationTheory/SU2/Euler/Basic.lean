/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Basic
import TauCeti.Analysis.Complex.Circle.HalfAngle

/-!
# Euler coordinates on `SU(2)`

The **Euler element** of the angles `(α, β, γ)` is

`euler α β γ = g_α b_β g_γ`, `g_α = diag(e^{iα/2}, e^{-iα/2})`,
`b_β = [[cos(β/2), sin(β/2)], [-sin(β/2), cos(β/2)]]`,

the spin-one-half value of Edmonds's operator `exp(iαJ_z) exp(iβJ_y) exp(iγJ_z)` (Edmonds
(4.1.9) and (4.1.13)). The torus factors are `TauCeti.SU2.torusExp (α/2)`.

## Main definitions

* `TauCeti.SU2.eulerMiddle β`: the middle factor `b_β`.
* `TauCeti.SU2.eulerMiddleX θ`: the one-parameter subgroup `exp(iθJ_x)`.
* `TauCeti.SU2.euler α β γ`: the Euler element.
* `TauCeti.SU2.eulerX φ θ ψ`: the Euler element of Vilenkin and Klimyk.
* `TauCeti.SU2.eulerBox`: the box `0 ≤ α < 2π`, `0 < β < π`, `-2π ≤ γ < 2π`.

## Main results

* `TauCeti.SU2.coe_euler`: the four entries of `euler α β γ`.
* `TauCeti.SU2.eulerMiddleX_eq_euler`: the `J_x` factor in Edmonds's Euler angles.
* `TauCeti.SU2.eulerMiddle_neg_eq_euler`: conjugation by `diag(i, -i)` reverses the middle
  Euler factor, `eulerMiddle (-β) = euler π β (-π)`.
* `TauCeti.SU2.coe_eulerX`: the four entries of `eulerX φ θ ψ`.
* `TauCeti.SU2.eulerX_eq_euler`, `TauCeti.SU2.euler_eq_eulerX`: the conversion between the two
  conventions.
* `TauCeti.SU2.eulerX_inv`: `(eulerX φ θ ψ)⁻¹ = eulerX (-ψ) (-θ) (-φ)`.
* `TauCeti.SU2.normSq_euler_apply_zero_zero`, `TauCeti.SU2.cos_eq_two_mul_normSq_euler_sub_one`:
  the squared modulus of the top-left entry determines the cosine of the middle angle.
* `TauCeti.SU2.eulerMiddle_mul_euler_apply_zero_zero`,
  `TauCeti.SU2.normSq_eulerMiddle_mul_euler_apply_zero_zero`: the top-left entry of
  `eulerMiddle β₁ * euler α₂ β₂ γ₂` and its squared modulus.
* `TauCeti.SU2.cos_of_euler_mul`: the middle angle of a product, by the spherical law of cosines.
* `TauCeti.SU2.trace_euler`: the trace `2 cos(β/2) cos((α + γ)/2)` of `euler α β γ`.
* `TauCeti.SU2.eulerMiddle_add`, `TauCeti.SU2.eulerMiddle_neg`, `TauCeti.SU2.euler_inv`: the
  middle factors form a one-parameter subgroup, and `(euler α β γ)⁻¹ = euler (-γ) (-β) (-α)`.
* `TauCeti.SU2.torusExp_mul_euler`, `TauCeti.SU2.euler_mul_torusExp`: the torus acts on the
  outer Euler angles by translation.
* `TauCeti.SU2.exists_euler_eq`: every element of `SU(2)` is `euler α β γ` with `0 ≤ α < 2π`,
  `0 ≤ β ≤ π`, `-2π ≤ γ < 2π`.
* `TauCeti.SU2.bijOn_euler`: on `eulerBox` the Euler map is a bijection onto the elements whose
  top row has two nonzero entries.
* `TauCeti.SU2.continuous_euler`: the Euler parametrization is continuous.

One angle ranges over an interval of length `4π`: shifting `γ` by `2π` negates the underlying
matrix of `euler α β γ`, and shifting it by `4π` restores it.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series 42, AMS, 1980, §2, p. 7 (the angle of a product).
* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton, 1957, §1.3 and §4.1.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  §6.1.1.

The definitions and the proofs of `exists_euler_eq` and `bijOn_euler` are ported from lean-SFVK,
`SFVK/SU2/Basic/Coordinates.lean`, `SFVK/SU2/Coordinates.lean` and
`SFVKMathlib/Analysis/Complex/EulerPhases.lean`.
-/

public section

open Complex Matrix Set
open scoped ComplexConjugate Real

namespace TauCeti.SU2

/-! ### The Euler factors -/

/-- Edmonds's middle Euler factor `exp(iβJ_y)` at spin one half (Edmonds (4.1.13)):
`[[cos(β/2), sin(β/2)], [-sin(β/2), cos(β/2)]]`. -/
noncomputable def eulerMiddle (β : ℝ) : SU2 :=
  ofPair (Real.cos (β / 2)) (Real.sin (β / 2)) (by
    rw [normSq_ofReal, normSq_ofReal]
    nlinarith [Real.cos_sq_add_sin_sq (β / 2)])

/-- The entries of the middle Euler factor. -/
@[simp]
theorem coe_eulerMiddle (β : ℝ) :
    (eulerMiddle β : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (β / 2) : ℂ), (Real.sin (β / 2) : ℂ);
        -(Real.sin (β / 2) : ℂ), (Real.cos (β / 2) : ℂ)] := by
  simp only [eulerMiddle, coe_ofPair, Complex.conj_ofReal]

/-- The middle factor at angle `0` is the identity. -/
@[simp]
theorem eulerMiddle_zero : eulerMiddle 0 = 1 := by
  apply Subtype.ext
  rw [coe_eulerMiddle, OneMemClass.coe_one, Matrix.one_fin_two]
  simp

/-- The middle factors form a one-parameter subgroup. -/
@[simp]
theorem eulerMiddle_add (β β' : ℝ) : eulerMiddle (β + β') = eulerMiddle β * eulerMiddle β' := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_eulerMiddle, coe_eulerMiddle, coe_eulerMiddle, Matrix.mul_fin_two,
    add_div, Real.cos_add, Real.sin_add]
  push_cast
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The middle factor at `-β` is the inverse of the middle factor at `β`. -/
@[simp]
theorem eulerMiddle_neg (β : ℝ) : eulerMiddle (-β) = (eulerMiddle β)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← eulerMiddle_add, neg_add_cancel, eulerMiddle_zero])

/-- **The Euler element** of Edmonds's angles `(α, β, γ)`, the spin-one-half value of
`exp(iαJ_z) exp(iβJ_y) exp(iγJ_z)`. -/
noncomputable def euler (α β γ : ℝ) : SU2 :=
  torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2)

/-- The Euler element as the product of its three factors. -/
theorem euler_def (α β γ : ℝ) :
    euler α β γ = torusExp (α / 2) * eulerMiddle β * torusExp (γ / 2) :=
  (rfl)

/-- With middle angle `0`, the Euler element is the torus element of the half-sum angle. -/
@[simp]
theorem euler_zero_middle (α γ : ℝ) : euler α 0 γ = torusExp ((α + γ) / 2) := by
  rw [euler_def, eulerMiddle_zero, mul_one, ← torusExp_add, add_div]

/-- With the first and third angles `0`, the Euler element is the middle factor. -/
@[simp]
theorem euler_zero_outer (β : ℝ) : euler 0 β 0 = eulerMiddle β := by
  rw [euler_def, zero_div, torusExp_zero, one_mul, mul_one]

/-- Multiplying an Euler element on the left by the torus element `torusExp θ` adds `2θ` to its
first angle. -/
theorem torusExp_mul_euler (θ α β γ : ℝ) : torusExp θ * euler α β γ = euler (2 * θ + α) β γ := by
  rw [euler_def, euler_def, ← mul_assoc, ← mul_assoc, ← torusExp_add]
  congr 3
  ring

/-- Multiplying an Euler element on the right by the torus element `torusExp θ` adds `2θ` to its
third angle. -/
theorem euler_mul_torusExp (α β γ θ : ℝ) : euler α β γ * torusExp θ = euler α β (γ + 2 * θ) := by
  rw [euler_def, euler_def, mul_assoc _ (torusExp _), ← torusExp_add]
  congr 2
  ring

/-- **The inverse of an Euler element**: `(euler α β γ)⁻¹ = euler (-γ) (-β) (-α)`. -/
theorem euler_inv (α β γ : ℝ) : (euler α β γ)⁻¹ = euler (-γ) (-β) (-α) := by
  rw [euler_def, euler_def, _root_.mul_inv_rev, _root_.mul_inv_rev, ← torusExp_neg, ← torusExp_neg,
    ← eulerMiddle_neg, neg_div, neg_div, mul_assoc]

/-- The parameter box `0 ≤ α < 2π`, `0 < β < π`, `-2π ≤ γ < 2π`. -/
noncomputable def eulerBox : Set (ℝ × ℝ × ℝ) :=
  Ico 0 (2 * π) ×ˢ Ioo 0 π ×ˢ Ico (-(2 * π)) (2 * π)

/-- The Euler box as a product of intervals. -/
theorem eulerBox_def : eulerBox = Ico 0 (2 * π) ×ˢ Ioo 0 π ×ˢ Ico (-(2 * π)) (2 * π) :=
  (rfl)

/-- Membership in the Euler box, coordinate by coordinate. -/
@[simp]
theorem mem_eulerBox {p : ℝ × ℝ × ℝ} :
    p ∈ eulerBox ↔ p.1 ∈ Ico 0 (2 * π) ∧ p.2.1 ∈ Ioo 0 π ∧
      p.2.2 ∈ Ico (-(2 * π)) (2 * π) := by
  simp only [eulerBox_def, mem_prod]

/-- **The Euler matrix.** The entries of `euler α β γ`. -/
@[simp]
theorem coe_euler (α β γ : ℝ) :
    (euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Real.cos (β / 2) * exp (I * ((α + γ) / 2)), Real.sin (β / 2) * exp (I * ((α - γ) / 2));
        -(Real.sin (β / 2) * exp (-(I * ((α - γ) / 2)))),
          Real.cos (β / 2) * exp (-(I * ((α + γ) / 2)))] := by
  -- the phases of the two torus factors combine to the half-sum and half-difference angles
  have hp (s t u : ℂ) (h : s + t = u) : exp s * exp t = exp u := by rw [← exp_add, h]
  rw [← hp ((α / 2 : ℝ) * I) ((γ / 2 : ℝ) * I) (I * ((α + γ) / 2)) (by push_cast; ring),
    ← hp ((α / 2 : ℝ) * I) (-((γ / 2 : ℝ) * I)) (I * ((α - γ) / 2)) (by push_cast; ring),
    ← hp (-((α / 2 : ℝ) * I)) ((γ / 2 : ℝ) * I) (-(I * ((α - γ) / 2))) (by push_cast; ring),
    ← hp (-((α / 2 : ℝ) * I)) (-((γ / 2 : ℝ) * I)) (-(I * ((α + γ) / 2))) (by push_cast; ring),
    euler_def, Submonoid.coe_mul, Submonoid.coe_mul, coe_torusExp, coe_torusExp, coe_eulerMiddle]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul] <;> ring

/-- The squared modulus of the top-left entry of `euler α β γ` is `cos² (β / 2)`. -/
theorem normSq_euler_apply_zero_zero (α β γ : ℝ) :
    normSq ((euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = Real.cos (β / 2) ^ 2 := by
  have he : I * ((α + γ) / 2) = ((α + γ) / 2 : ℝ) * I := by
    push_cast
    ring
  rw [coe_euler]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, normSq_mul, normSq_ofReal, he]
  rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
  ring

/-- The middle Euler angle from the top-left entry: `cos β = 2 |g₀₀|² - 1` for
`g = euler α β γ`. -/
theorem cos_eq_two_mul_normSq_euler_sub_one (α β γ : ℝ) :
    Real.cos β = 2 * normSq ((euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0) - 1 := by
  rw [normSq_euler_apply_zero_zero, ← Real.cos_two_mul, mul_div_cancel₀ β two_ne_zero]

/-- The top-left entry of `eulerMiddle β₁ * euler α₂ β₂ γ₂` is the phase `e^{i γ₂ / 2}` times
`(c₁ c₂ - s₁ s₂) C + i (c₁ c₂ + s₁ s₂) S`, where `c`, `s`, `C` and `S` are the cosines and sines
of `β₁ / 2`, `β₂ / 2` and `α₂ / 2`. -/
theorem eulerMiddle_mul_euler_apply_zero_zero (β₁ α₂ β₂ γ₂ : ℝ) :
    ((eulerMiddle β₁ * euler α₂ β₂ γ₂ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      exp ((γ₂ / 2 : ℝ) * I) *
        (((Real.cos (β₁ / 2) * Real.cos (β₂ / 2) - Real.sin (β₁ / 2) * Real.sin (β₂ / 2)) *
            Real.cos (α₂ / 2) : ℝ) +
          ((Real.cos (β₁ / 2) * Real.cos (β₂ / 2) + Real.sin (β₁ / 2) * Real.sin (β₂ / 2)) *
            Real.sin (α₂ / 2) : ℝ) * I) := by
  have h₁ : exp (I * ((α₂ + γ₂) / 2)) = exp ((γ₂ / 2 : ℝ) * I) *
      ((Real.cos (α₂ / 2) : ℂ) + (Real.sin (α₂ / 2) : ℂ) * I) := by
    rw [ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_add]
    congr 1
    push_cast
    ring
  have h₂ : exp (-(I * ((α₂ - γ₂) / 2))) = exp ((γ₂ / 2 : ℝ) * I) *
      ((Real.cos (α₂ / 2) : ℂ) - (Real.sin (α₂ / 2) : ℂ) * I) := by
    have hneg (x : ℂ) : Complex.cos x - Complex.sin x * I =
        Complex.cos (-x) + Complex.sin (-x) * I := by
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [ofReal_cos, ofReal_sin, hneg, ← exp_mul_I, ← exp_add]
    congr 1
    push_cast
    ring
  rw [Submonoid.coe_mul, coe_eulerMiddle, coe_euler, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, h₂, ofReal_mul,
    ofReal_add, ofReal_sub]
  ring

/-- The squared modulus of the top-left entry of `eulerMiddle β₁ * euler α₂ β₂ γ₂` is
`(1 + cos β₁ cos β₂ - sin β₁ sin β₂ cos α₂) / 2`. -/
theorem normSq_eulerMiddle_mul_euler_apply_zero_zero (β₁ α₂ β₂ γ₂ : ℝ) :
    normSq (((eulerMiddle β₁ * euler α₂ β₂ γ₂ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) =
      (1 + Real.cos β₁ * Real.cos β₂ - Real.sin β₁ * Real.sin β₂ * Real.cos α₂) / 2 := by
  -- Express the full angles through the half angles.
  have hc (x : ℝ) : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ x two_ne_zero]
  have hs (x : ℝ) : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ x two_ne_zero]
  have h₁ := Real.cos_sq_add_sin_sq (β₁ / 2)
  have h₂ := Real.cos_sq_add_sin_sq (β₂ / 2)
  have h₃ := Real.cos_sq_add_sin_sq (α₂ / 2)
  rw [eulerMiddle_mul_euler_apply_zero_zero, normSq_mul, normSq_eq_norm_sq,
    norm_exp_ofReal_mul_I, one_pow, one_mul, normSq_add_mul_I, hc β₁, hc β₂, hc α₂, hs β₁, hs β₂]
  linear_combination
    (Real.cos (β₁ / 2) ^ 2 * Real.cos (β₂ / 2) ^ 2 + Real.sin (β₁ / 2) ^ 2 * Real.sin (β₂ / 2) ^ 2 +
        2 * Real.cos (β₁ / 2) * Real.cos (β₂ / 2) * Real.sin (β₁ / 2) * Real.sin (β₂ / 2)) * h₃ +
      Real.sin (β₂ / 2) ^ 2 * h₁ + (1 - Real.cos (β₁ / 2) ^ 2) * h₂

/-- **The angle of a product.** If `eulerMiddle β₁ * euler α₂ β₂ γ₂ = euler α β γ`, then
`cos β = cos β₁ cos β₂ - sin β₁ sin β₂ cos α₂` (Dieudonné, §2). -/
theorem cos_of_euler_mul {β₁ α₂ β₂ γ₂ α β γ : ℝ}
    (h : eulerMiddle β₁ * euler α₂ β₂ γ₂ = euler α β γ) :
    Real.cos β = Real.cos β₁ * Real.cos β₂ - Real.sin β₁ * Real.sin β₂ * Real.cos α₂ := by
  rw [cos_eq_two_mul_normSq_euler_sub_one α β γ, ← h,
    normSq_eulerMiddle_mul_euler_apply_zero_zero]
  ring

/-- **The trace of the Euler matrix** is `2 cos(β/2) cos((α + γ)/2)`. -/
theorem trace_euler (α β γ : ℝ) :
    Matrix.trace (euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) =
      ((2 * Real.cos (β / 2) * Real.cos ((α + γ) / 2) : ℝ) : ℂ) := by
  have h := Complex.two_cos ((α + γ) / 2)
  rw [neg_mul, mul_comm _ I] at h
  rw [coe_euler, Matrix.trace_fin_two_of, ← mul_add, ← h]
  push_cast
  ring

/-! ### The one-parameter subgroup `exp(itJ_x)` -/

/-- The middle factor `[[cos(θ/2), i sin(θ/2)], [i sin(θ/2), cos(θ/2)]]` of Vilenkin and
Klimyk, which is `exp(iθJ_x)` at spin one half. -/
noncomputable def eulerMiddleX (θ : ℝ) : SU2 :=
  ofPair (Real.cos (θ / 2)) (I * Real.sin (θ / 2)) (by
    rw [normSq_ofReal, normSq_mul, normSq_I, normSq_ofReal, one_mul]
    nlinarith [Real.cos_sq_add_sin_sq (θ / 2)])

/-- The entries of `eulerMiddleX θ`. -/
@[simp]
theorem coe_eulerMiddleX (θ : ℝ) :
    (eulerMiddleX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (θ / 2) : ℂ), I * Real.sin (θ / 2);
        I * Real.sin (θ / 2), (Real.cos (θ / 2) : ℂ)] := by
  simp only [eulerMiddleX, coe_ofPair, map_mul, conj_I, Complex.conj_ofReal, neg_mul, neg_neg]

/-- The factor `exp(iθJ_x)` at angle `0` is the identity. -/
@[simp]
theorem eulerMiddleX_zero : eulerMiddleX 0 = 1 := by
  apply Subtype.ext
  rw [coe_eulerMiddleX, OneMemClass.coe_one, Matrix.one_fin_two]
  simp

/-- The factors `exp(iθJ_x)` form a one-parameter subgroup. -/
@[simp]
theorem eulerMiddleX_add (θ θ' : ℝ) :
    eulerMiddleX (θ + θ') = eulerMiddleX θ * eulerMiddleX θ' := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_eulerMiddleX, coe_eulerMiddleX, coe_eulerMiddleX,
    Matrix.mul_fin_two, add_div, Real.cos_add, Real.sin_add]
  push_cast
  congr 1
  ext i j
  -- the diagonal entries use `I * I = -1`
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-(sin ((θ : ℂ) / 2) * sin ((θ' : ℂ) / 2))) * I_mul_I
  · ring
  · ring
  · linear_combination (-(sin ((θ : ℂ) / 2) * sin ((θ' : ℂ) / 2))) * I_mul_I

/-- The factor `exp(iθJ_x)` at `-θ` is the inverse of the factor at `θ`. -/
@[simp]
theorem eulerMiddleX_neg (θ : ℝ) : eulerMiddleX (-θ) = (eulerMiddleX θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← eulerMiddleX_add, neg_add_cancel, eulerMiddleX_zero])

/-- `exp(iθJ_x)` is `exp(iθJ_y)` conjugated by the torus element of angle `π / 4`: in Euler
angles, `eulerMiddleX θ = euler (π / 2) θ (-(π / 2))`. -/
theorem eulerMiddleX_eq_euler (θ : ℝ) : eulerMiddleX θ = euler (π / 2) θ (-(π / 2)) := by
  have h₀ : I * ((((π / 2 : ℝ) : ℂ) + ((-(π / 2) : ℝ) : ℂ)) / 2) = 0 := by
    push_cast
    ring
  have h₁ : I * ((((π / 2 : ℝ) : ℂ) - ((-(π / 2) : ℝ) : ℂ)) / 2) = (π / 2 : ℂ) * I := by
    push_cast
    ring
  refine eq_of_topRow_eq ?_ ?_
  · rw [coe_eulerMiddleX, coe_euler]
    simp only [Matrix.of_apply, Matrix.cons_val_zero]
    rw [h₀, exp_zero, mul_one]
  · rw [coe_eulerMiddleX, coe_euler]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h₁, exp_pi_div_two_mul_I, mul_comm]

/-- Conjugation by the torus element `torusExp (π / 2) = diag(i, -i)` reverses the angle of the
middle Euler factor: in Euler angles, `eulerMiddle (-β) = euler π β (-π)`. -/
theorem eulerMiddle_neg_eq_euler (β : ℝ) : eulerMiddle (-β) = euler π β (-π) := by
  have h₀ : I * (((π : ℝ) + ((-π : ℝ) : ℂ)) / 2) = 0 := by
    push_cast
    ring
  have h₁ : I * (((π : ℝ) - ((-π : ℝ) : ℂ)) / 2) = π * I := by
    push_cast
    ring
  refine eq_of_topRow_eq ?_ ?_
  · rw [coe_eulerMiddle, coe_euler, h₀]
    simp [neg_div]
  · rw [coe_eulerMiddle, coe_euler, h₁, exp_pi_mul_I]
    simp [neg_div]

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

/-! ### Covering and bijectivity -/

/-- The top-left entry of `euler α β γ` through `Circle.exp`. -/
private theorem euler_topLeft (α β γ : ℝ) :
    (euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (Real.cos (β / 2) : ℂ) * (Circle.exp ((α + γ) / 2) : ℂ) := by
  rw [coe_euler, Circle.coe_exp]
  simp [mul_comm I]

/-- The top-right entry of `euler α β γ` through `Circle.exp`. -/
private theorem euler_topRight (α β γ : ℝ) :
    (euler α β γ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      (Real.sin (β / 2) : ℂ) * (Circle.exp ((α - γ) / 2) : ℂ) := by
  rw [coe_euler, Circle.coe_exp]
  simp [mul_comm I]

/-- **Euler angles cover SU(2).** Every element is `euler α β γ` with `0 ≤ α < 2π`, `0 ≤ β ≤ π`,
`-2π ≤ γ < 2π`. -/
theorem exists_euler_eq (g : SU2) :
    ∃ α β γ, α ∈ Ico 0 (2 * π) ∧ β ∈ Icc 0 π ∧ γ ∈ Ico (-(2 * π)) (2 * π) ∧
      euler α β γ = g := by
  set a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  have hsq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := norm_apply_zero_zero_sq_add_norm_apply_zero_one_sq g
  set β := 2 * Real.arccos ‖a‖
  have hβ : β ∈ Icc 0 π := ⟨by linarith [Real.arccos_nonneg ‖a‖],
    by linarith [Real.arccos_le_pi_div_two.mpr (norm_nonneg a)]⟩
  have hβ2 : β / 2 = Real.arccos ‖a‖ := mul_div_cancel_left₀ _ two_ne_zero
  have hcos : Real.cos (β / 2) = ‖a‖ := by
    rw [hβ2]
    exact Real.cos_arccos (by linarith [norm_nonneg a]) (by nlinarith [sq_nonneg ‖b‖])
  have hsin : Real.sin (β / 2) = ‖b‖ := by
    rw [hβ2, Real.sin_arccos, (by linarith : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2),
      Real.sqrt_sq (norm_nonneg b)]
  obtain ⟨α, hα, γ, hγ, ha, hb⟩ :=
    Circle.exists_exp_add_half_and_sub_half (Circle.exp (arg a)) (Circle.exp (arg b))
  refine ⟨α, β, γ, hα, hβ, hγ, eq_of_topRow_eq ?_ ?_⟩
  · rw [euler_topLeft, hcos, ha, Circle.coe_exp, norm_mul_exp_arg_mul_I]
  · rw [euler_topRight, hsin, hb, Circle.coe_exp, norm_mul_exp_arg_mul_I]

/-- **Euler angles are a bijection on the generic set.** On `eulerBox` the parametrization is a
bijection onto the elements whose first row has two nonzero entries. -/
theorem bijOn_euler :
    BijOn (fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2) eulerBox
      {g : SU2 | (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0} := by
  have hcos {β : ℝ} (hβ : β ∈ Ioo 0 π) : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩
  have hsin {β : ℝ} (hβ : β ∈ Ioo 0 π) : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2, Real.pi_pos])
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨α, β, γ⟩ hp
    have hβ := (mem_eulerBox.mp hp).2.1
    simp only [mem_ofPred_eq, euler_topLeft, euler_topRight, mul_ne_zero_iff,
      Complex.ofReal_ne_zero]
    exact ⟨⟨(hcos hβ).ne', Circle.coe_ne_zero _⟩, (hsin hβ).ne', Circle.coe_ne_zero _⟩
  · rintro ⟨α, β, γ⟩ hp ⟨α', β', γ'⟩ hp' heq
    obtain ⟨hα, hβ, hγ⟩ := mem_eulerBox.mp hp
    obtain ⟨hα', hβ', hγ'⟩ := mem_eulerBox.mp hp'
    have ha := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) heq
    have hb := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) heq
    simp only [euler_topLeft, euler_topRight] at ha hb
    have hmid : β = β' := by
      have hn := congrArg norm ha
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hcos hβ), abs_of_pos (hcos hβ')] at hn
      have hh := Real.strictAntiOn_cos.injOn (x₁ := β / 2) (x₂ := β' / 2)
        ⟨by linarith [hβ.1], by linarith [hβ.2, Real.pi_pos]⟩
        ⟨by linarith [hβ'.1], by linarith [hβ'.2, Real.pi_pos]⟩ hn
      linarith
    subst β'
    have hpA : Circle.exp ((α + γ) / 2) = Circle.exp ((α' + γ') / 2) :=
      Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hcos hβ).ne') ha)
    have hpB : Circle.exp ((α - γ) / 2) = Circle.exp ((α' - γ') / 2) :=
      Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hsin hβ).ne') hb)
    have hangles := Circle.injOn_exp_add_half_sub_half (x₁ := (α, γ)) (mem_prod.mpr ⟨hα, hγ⟩)
      (x₂ := (α', γ')) (mem_prod.mpr ⟨hα', hγ'⟩) (Prod.ext hpA hpB)
    exact congrArg (fun p : ℝ × ℝ ↦ (p.1, β, p.2)) hangles
  · intro g hg
    obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := exists_euler_eq g
    have hb : β ∈ Ioo 0 π := by
      constructor
      · refine lt_of_le_of_ne hβ.1 fun heq ↦ ?_
        subst β
        exact hg (by simp)
      · refine lt_of_le_of_ne hβ.2 fun heq ↦ ?_
        subst β
        exact hg (by simp [euler_topLeft, Real.cos_pi_div_two])
    exact ⟨(α, β, γ), mem_eulerBox.mpr ⟨hα, hb, hγ⟩, rfl⟩

/-! ### Continuity -/

/-- The middle Euler factor depends continuously on its angle. -/
@[fun_prop]
theorem continuous_eulerMiddle : Continuous eulerMiddle := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_eulerMiddle]
  fun_prop

/-- The Euler parametrization is continuous in the three angles. -/
theorem continuous_euler : Continuous fun p : ℝ × ℝ × ℝ ↦ euler p.1 p.2.1 p.2.2 := by
  simp only [euler_def]
  fun_prop

end TauCeti.SU2
