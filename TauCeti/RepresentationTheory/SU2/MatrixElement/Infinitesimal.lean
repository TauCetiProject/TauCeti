/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Infinitesimal operators of the irreducible representations of `SU(2)`

In the weight basis `e_0, …, e_d` of the irreducible representation of `SU(2)` of dimension
`d + 1` (spin `j = d / 2`, magnetic number `m = i - d / 2` at index `i`), the angular momentum
operators act by `J_z e_m = m e_m` and `J_± e_m = √((j ∓ m) (j ± m + 1)) e_{m ± 1}`, with
`J_± = J_x ± i J_y`. This file defines the matrices of `i J_x`, `i J_y` and `i J_z`, proves their
commutation relations and the value of the Casimir operator, and identifies them as the
derivatives at the identity of the matrix elements `TauCeti.SU2.matrixElement` along the three
one-parameter subgroups `exp(itJ_x)`, `exp(itJ_y)` and `exp(itJ_z)`. Differentiating the group
law then gives the right derivatives of the matrix elements at every point of the group.

The commutators are computed from the ladder matrices: `J₊ J₋` and `J₋ J₊` are diagonal, and
`J_z` shifts the ladder matrices by `± 1`. The derivative along `exp(itJ_y)` is the derivative
at `0` of the Wigner function `d^j_{m'm}`, computed from its explicit sum, in which at most one
term has a nonzero derivative at `0`; the derivative along `exp(itJ_x)` follows by conjugating
with the diagonal torus, since `exp(itJ_x) = exp(i(π/2)J_z) exp(itJ_y) exp(-i(π/2)J_z)`.

## Main definitions

* `TauCeti.SU2.lieMatrixX`, `TauCeti.SU2.lieMatrixY`, `TauCeti.SU2.lieMatrixZ`: the matrices of
  `i J_x`, `i J_y`, `i J_z`.
* `TauCeti.SU2.raisingMatrix`, `TauCeti.SU2.loweringMatrix`: the matrices of `J₊` and `J₋`.
* `TauCeti.SU2.eulerMiddleX`: the one-parameter subgroup `exp(iθJ_x)` of `SU(2)`.

## Main results

* `TauCeti.SU2.lieMatrixX_eq`, `TauCeti.SU2.lieMatrixY_eq`, `TauCeti.SU2.raisingMatrix_eq`,
  `TauCeti.SU2.loweringMatrix_eq`: the relations `i J_x = (i / 2) (J₋ + J₊)`,
  `i J_y = (1 / 2) (J₊ - J₋)` and `J_± = J_x ± i J_y`.
* `TauCeti.SU2.commutator_lieMatrixX_lieMatrixY`, `TauCeti.SU2.commutator_lieMatrixY_lieMatrixZ`,
  `TauCeti.SU2.commutator_lieMatrixZ_lieMatrixX`: the commutation relations.
* `TauCeti.SU2.casimir_lieMatrix`: the Casimir operator is the scalar `-j (j + 1)`.
* `TauCeti.SU2.hasDerivAt_wignerSmallD_zero`: the derivative of `d^j_{m'm}` at `0`.
* `TauCeti.SU2.eulerMiddleX_eq_euler`: `exp(iθJ_x)` in Euler angles.
* `TauCeti.SU2.hasDerivAt_matrixElement_mul_eulerMiddleX`,
  `TauCeti.SU2.hasDerivAt_matrixElement_mul_eulerMiddle`,
  `TauCeti.SU2.hasDerivAt_matrixElement_mul_torusExp`: the right derivatives of the matrix
  elements at a point `g` of the group, as `D(g)` times the matrices above.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (2.3.16), p. 17, and (4.1.6)–(4.1.9), pp. 54–55.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.2.2, p. 277.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984,
  (8.4.9)–(8.4.11), p. 297.
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, §5-16,
  (5.136)–(5.138), pp. 215–216.
-/

public section

open Complex Finset Matrix
open scoped Real

namespace TauCeti.SU2

/-! ### The matrices -/

/-- The matrix of `i J_x` in the basis `e_i`, with `m = i - d / 2`: the derivative at `0` of the
matrix elements along `eulerMiddleX t = exp(itJ_x)`. Its nonzero entries are
`(i / 2) √(j (d - j + 1))` at `(j - 1, j)` and `(i / 2) √((d - j) (j + 1))` at `(j + 1, j)`. -/
noncomputable def lieMatrixX (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun k j ↦
  if (k : ℕ) + 1 = j then I / 2 * Real.sqrt ((j : ℕ) * (d - j + 1 : ℕ))
  else if (k : ℕ) = j + 1 then I / 2 * Real.sqrt ((d - j : ℕ) * ((j : ℕ) + 1))
  else 0

/-- The matrix of `i J_y` in the basis `e_i`: the derivative at `0` of the matrix elements
along `eulerMiddle t = exp(itJ_y)`. Its nonzero entries are `-(1 / 2) √(j (d - j + 1))` at
`(j - 1, j)` and `(1 / 2) √((d - j) (j + 1))` at `(j + 1, j)`. -/
noncomputable def lieMatrixY (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun k j ↦
  if (k : ℕ) + 1 = j then -(1 / 2 * Real.sqrt ((j : ℕ) * (d - j + 1 : ℕ)))
  else if (k : ℕ) = j + 1 then 1 / 2 * Real.sqrt ((d - j : ℕ) * ((j : ℕ) + 1))
  else 0

/-- The matrix of `i J_z` in the basis `e_i`: the diagonal matrix with entries `i m`,
`m = j - d / 2`. -/
noncomputable def lieMatrixZ (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal fun j ↦ I * magneticWeight d j

/-- The matrix of the lowering operator `J₋ = J_x - i J_y` in the basis `e_i`: it sends `e_m` to
`√((j + m) (j - m + 1)) e_{m-1}`, so its nonzero entries are `√(j (d - j + 1))` at
`(j - 1, j)`. -/
noncomputable def loweringMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun k j ↦
    if (k : ℕ) + 1 = j then (Real.sqrt ((j : ℕ) * (d - j + 1 : ℕ)) : ℂ) else 0

/-- The matrix of the raising operator `J₊ = J_x + i J_y` in the basis `e_i`: it sends `e_m` to
`√((j - m) (j + m + 1)) e_{m+1}` (Edmonds (2.3.16)), so its nonzero entries are
`√((d - j) (j + 1))` at `(j + 1, j)`. -/
noncomputable def raisingMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun k j ↦
    if (k : ℕ) = j + 1 then (Real.sqrt ((d - j : ℕ) * ((j : ℕ) + 1)) : ℂ) else 0

variable (d : ℕ)

/-- The entries of `lieMatrixX`. -/
theorem lieMatrixX_apply (k j : Fin (d + 1)) :
    lieMatrixX d k j =
      if (k : ℕ) + 1 = j then I / 2 * Real.sqrt ((j : ℕ) * (d - j + 1 : ℕ))
      else if (k : ℕ) = j + 1 then I / 2 * Real.sqrt ((d - j : ℕ) * ((j : ℕ) + 1))
      else 0 :=
  (rfl)

/-- The entries of `lieMatrixY`. -/
theorem lieMatrixY_apply (k j : Fin (d + 1)) :
    lieMatrixY d k j =
      if (k : ℕ) + 1 = j then -(1 / 2 * (Real.sqrt ((j : ℕ) * (d - j + 1 : ℕ)) : ℂ))
      else if (k : ℕ) = j + 1 then 1 / 2 * (Real.sqrt ((d - j : ℕ) * ((j : ℕ) + 1)) : ℂ)
      else 0 :=
  (rfl)

/-- `lieMatrixZ` is the diagonal matrix with entries `i m`. -/
theorem lieMatrixZ_def :
    lieMatrixZ d = Matrix.diagonal fun j : Fin (d + 1) ↦ I * magneticWeight d j :=
  (rfl)

/-- The entries of the lowering matrix. -/
@[simp]
theorem loweringMatrix_apply (k j : Fin (d + 1)) :
    loweringMatrix d k j =
      if (k : ℕ) + 1 = j then (Real.sqrt ((j : ℕ) * (d - j + 1 : ℕ)) : ℂ) else 0 :=
  (rfl)

/-- The entries of the raising matrix. -/
@[simp]
theorem raisingMatrix_apply (k j : Fin (d + 1)) :
    raisingMatrix d k j =
      if (k : ℕ) = j + 1 then (Real.sqrt ((d - j : ℕ) * ((j : ℕ) + 1)) : ℂ) else 0 :=
  (rfl)

/-- `i J_x = (i / 2) (J₋ + J₊)`. -/
theorem lieMatrixX_eq :
    lieMatrixX d = (I / 2) • (loweringMatrix d + raisingMatrix d) := by
  ext k j
  rw [lieMatrixX_apply, Matrix.smul_apply, Matrix.add_apply, loweringMatrix_apply,
    raisingMatrix_apply, smul_eq_mul]
  split_ifs with h₁ h₂ <;> first | omega | simp

/-- `i J_y = (1 / 2) (J₊ - J₋)`. -/
theorem lieMatrixY_eq :
    lieMatrixY d = (1 / 2 : ℂ) • (raisingMatrix d - loweringMatrix d) := by
  ext k j
  rw [lieMatrixY_apply, Matrix.smul_apply, Matrix.sub_apply, loweringMatrix_apply,
    raisingMatrix_apply, smul_eq_mul]
  split_ifs with h₁ h₂ <;> first | omega | simp

/-- **The raising operator** `J₊ = J_x + i J_y = -i (i J_x + i (i J_y))`. -/
theorem raisingMatrix_eq :
    raisingMatrix d = -I • (lieMatrixX d + I • lieMatrixY d) := by
  have h₁ : -I * (I / 2) = 1 / 2 := by
    rw [neg_mul, mul_div_assoc', I_mul_I]
    ring
  have h₂ : -I * I * (1 / 2) = 1 / 2 := by
    rw [neg_mul, I_mul_I]
    ring
  rw [lieMatrixX_eq, lieMatrixY_eq, smul_add, smul_smul, smul_smul, smul_smul, h₁, h₂]
  module

/-- **The lowering operator** `J₋ = J_x - i J_y = -i (i J_x - i (i J_y))`. -/
theorem loweringMatrix_eq :
    loweringMatrix d = -I • (lieMatrixX d - I • lieMatrixY d) := by
  have h₁ : -I * (I / 2) = 1 / 2 := by
    rw [neg_mul, mul_div_assoc', I_mul_I]
    ring
  have h₂ : -I * I * (1 / 2) = 1 / 2 := by
    rw [neg_mul, I_mul_I]
    ring
  rw [lieMatrixX_eq, lieMatrixY_eq, smul_sub, smul_smul, smul_smul, smul_smul, h₁, h₂]
  module

/-- `J₊ J₋` is diagonal, with entries `k (d - k + 1) = (j + m) (j - m + 1)`. -/
theorem raisingMatrix_mul_loweringMatrix :
    raisingMatrix d * loweringMatrix d =
      Matrix.diagonal fun k : Fin (d + 1) ↦ ((k : ℕ) * (d - k + 1 : ℕ) : ℂ) := by
  ext ⟨k, hk⟩ j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  rcases k with _ | k
  · rw [Finset.sum_eq_zero fun μ _ ↦ by rw [raisingMatrix_apply, ite_eq_right (by simp), zero_mul]]
    split_ifs <;> simp
  · rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp only [raisingMatrix_apply, loweringMatrix_apply, ite_true]
      by_cases hj : k + 1 = j
      · rw [ite_eq_left hj, ite_eq_left (Fin.ext hj), ← hj, ← ofReal_mul]
        have h : d - (k + 1) + 1 = d - k := by omega
        rw [h, mul_comm ((d - k : ℕ) : ℝ), Nat.cast_add_one, Real.mul_self_sqrt (by positivity)]
        push_cast
        ring
      · rw [ite_eq_right hj, mul_zero, ite_eq_right fun h ↦ hj (congrArg Fin.val h)]
    · intro μ _ hμ
      rw [raisingMatrix_apply, ite_eq_right fun h ↦ hμ (Fin.ext (by simpa using h.symm)), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `J₋ J₊` is diagonal, with entries `(k + 1) (d - k) = (j - m) (j + m + 1)`. -/
theorem loweringMatrix_mul_raisingMatrix :
    loweringMatrix d * raisingMatrix d =
      Matrix.diagonal fun k : Fin (d + 1) ↦ (((k : ℕ) + 1) * (d - k : ℕ) : ℂ) := by
  ext ⟨k, hk⟩ j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hkd
  · rw [Finset.sum_eq_zero fun μ _ ↦ by
      rw [loweringMatrix_apply, ite_eq_right (by have := μ.isLt; rw [Fin.val_mk]; omega), zero_mul]]
    split_ifs <;> simp
  · rw [Finset.sum_eq_single ⟨k + 1, by omega⟩]
    · simp only [raisingMatrix_apply, loweringMatrix_apply, ite_true]
      by_cases hj : k = j
      · rw [ite_eq_left (congrArg (· + 1) hj), ite_eq_left (Fin.ext hj), ← hj, ← ofReal_mul]
        have h : d - (k + 1) + 1 = d - k := by omega
        rw [h, mul_comm ((d - k : ℕ) : ℝ), Nat.cast_add_one, Real.mul_self_sqrt (by positivity)]
        push_cast
        ring
      · rw [ite_eq_right fun h ↦ hj (Nat.succ_injective h), mul_zero,
          ite_eq_right fun h ↦ hj (congrArg Fin.val h)]
    · intro μ _ hμ
      rw [loweringMatrix_apply, ite_eq_right fun h ↦ hμ (Fin.ext (by simpa using h.symm)),
        zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `[i J_z, J₊] = i J₊`: the raising operator raises the weight by one. -/
theorem lieMatrixZ_mul_raisingMatrix_sub :
    lieMatrixZ d * raisingMatrix d - raisingMatrix d * lieMatrixZ d = I • raisingMatrix d := by
  ext k j
  rw [lieMatrixZ_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, raisingMatrix_apply, smul_eq_mul, magneticWeight_def, magneticWeight_def]
  split_ifs with h
  · rw [h]
    push_cast
    ring
  · ring

/-- `[i J_z, J₋] = -i J₋`: the lowering operator lowers the weight by one. -/
theorem lieMatrixZ_mul_loweringMatrix_sub :
    lieMatrixZ d * loweringMatrix d - loweringMatrix d * lieMatrixZ d =
      -(I • loweringMatrix d) := by
  ext k j
  rw [lieMatrixZ_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.neg_apply, Matrix.smul_apply, loweringMatrix_apply, smul_eq_mul, magneticWeight_def,
    magneticWeight_def]
  split_ifs with h
  · rw [← h]
    push_cast
    ring
  · ring

/-- **The commutation relation** `[i J_x, i J_y] = -i J_z`. -/
theorem commutator_lieMatrixX_lieMatrixY :
    lieMatrixX d * lieMatrixY d - lieMatrixY d * lieMatrixX d = -lieMatrixZ d := by
  have h : lieMatrixX d * lieMatrixY d - lieMatrixY d * lieMatrixX d =
      (I / 2) • (loweringMatrix d * raisingMatrix d - raisingMatrix d * loweringMatrix d) := by
    rw [lieMatrixX_eq, lieMatrixY_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, mul_sub, sub_mul]
    module
  rw [h, loweringMatrix_mul_raisingMatrix, raisingMatrix_mul_loweringMatrix, lieMatrixZ_def,
    Matrix.diagonal_sub, ← Matrix.diagonal_smul, Matrix.diagonal_neg]
  congr 1
  funext k
  have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
  simp only [Pi.smul_apply, smul_eq_mul, magneticWeight_def]
  push_cast [Nat.cast_sub hk]
  ring

/-- **The commutation relation** `[i J_y, i J_z] = -i J_x`. -/
theorem commutator_lieMatrixY_lieMatrixZ :
    lieMatrixY d * lieMatrixZ d - lieMatrixZ d * lieMatrixY d = -lieMatrixX d := by
  rw [lieMatrixX_eq, lieMatrixY_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul,
    eq_add_of_sub_eq (lieMatrixZ_mul_raisingMatrix_sub d),
    eq_add_of_sub_eq (lieMatrixZ_mul_loweringMatrix_sub d)]
  module

/-- **The commutation relation** `[i J_z, i J_x] = -i J_y`. -/
theorem commutator_lieMatrixZ_lieMatrixX :
    lieMatrixZ d * lieMatrixX d - lieMatrixX d * lieMatrixZ d = -lieMatrixY d := by
  have h : lieMatrixZ d * lieMatrixX d - lieMatrixX d * lieMatrixZ d =
      (I / 2) • ((lieMatrixZ d * loweringMatrix d - loweringMatrix d * lieMatrixZ d) +
        (lieMatrixZ d * raisingMatrix d - raisingMatrix d * lieMatrixZ d)) := by
    rw [lieMatrixX_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul]
    module
  have hI : I / 2 * I = -(1 / 2) := by
    rw [div_mul_eq_mul_div, I_mul_I]
    ring
  rw [h, lieMatrixZ_mul_loweringMatrix_sub, lieMatrixZ_mul_raisingMatrix_sub, lieMatrixY_eq]
  simp only [smul_add, smul_neg, smul_smul, hI]
  module

/-- **The Casimir operator** is the scalar `-j (j + 1)`, `j = d / 2`:
`(i J_x)² + (i J_y)² + (i J_z)² = -(d / 2) (d / 2 + 1)`. -/
theorem casimir_lieMatrix :
    lieMatrixX d * lieMatrixX d + lieMatrixY d * lieMatrixY d + lieMatrixZ d * lieMatrixZ d =
      -(((d : ℂ) / 2) * ((d : ℂ) / 2 + 1)) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) := by
  have hI : I / 2 * (I / 2) = -(1 / 4) := by
    rw [div_mul_div_comm, I_mul_I]
    ring
  have h : lieMatrixX d * lieMatrixX d + lieMatrixY d * lieMatrixY d =
      -((1 / 2 : ℂ) •
        (loweringMatrix d * raisingMatrix d + raisingMatrix d * loweringMatrix d)) := by
    rw [lieMatrixX_eq, lieMatrixY_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [mul_add, add_mul, mul_sub, sub_mul]
    module
  rw [h, loweringMatrix_mul_raisingMatrix, raisingMatrix_mul_loweringMatrix, lieMatrixZ_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, ← Matrix.diagonal_smul,
    Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1
  funext k
  have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
  have hI2 : I * I = -1 := I_mul_I
  simp only [Pi.smul_apply, smul_eq_mul, magneticWeight_def]
  push_cast [Nat.cast_sub hk]
  linear_combination ((k : ℂ) - d / 2) ^ 2 * hI2

/-! ### The derivative of `d^j` at the identity -/

/-- The derivative at `0` of `cos (t / 2) ^ a * sin (t / 2) ^ b` is `1 / 2` if `b = 1` and `0`
otherwise. -/
private theorem hasDerivAt_cos_half_pow_mul_sin_half_pow (a b : ℕ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) ^ a * Real.sin (t / 2) ^ b)
      (if b = 1 then 1 / 2 else 0) 0 := by
  have hc := ((hasDerivAt_id' (0 : ℝ)).div_const 2).cos
  have hs := ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin
  refine ((hc.pow a).mul (hs.pow b)).congr_deriv ?_
  rcases b with _ | _ | b <;> simp

/-- For admissible indices, the derivative of `d^j_{m'm}` at `0` is the `s`-sum of its
coefficients at the terms with a single factor `sin (β / 2)`. -/
private theorem hasDerivAt_wignerSmallD_zero_sum {d i k : ℕ} (hi : i ≤ d) (hk : k ≤ d) :
    HasDerivAt (wignerSmallD d i k)
      (Real.sqrt ((i.factorial * (d - i).factorial : ℕ) / (k.factorial * (d - k).factorial : ℕ)) *
        ∑ s ∈ range (d - i + 1), ((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) *
          (-1) ^ (d - i - s) * (if 2 * d - i - k - 2 * s = 1 then 1 / 2 else 0)) 0 := by
  have hf : wignerSmallD d i k = fun β ↦
      Real.sqrt ((i.factorial * (d - i).factorial : ℕ) / (k.factorial * (d - k).factorial : ℕ)) *
        ∑ s ∈ range (d - i + 1), ((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) *
          (-1) ^ (d - i - s) * Real.cos (β / 2) ^ (2 * s + i + k - d) *
            Real.sin (β / 2) ^ (2 * d - i - k - 2 * s) := by
    funext β
    rw [wignerSmallD_def, ite_eq_left ⟨hi, hk⟩]
  rw [hf]
  refine (HasDerivAt.fun_sum fun s _ ↦ ?_).const_mul _
  simpa only [mul_assoc] using (hasDerivAt_cos_half_pow_mul_sin_half_pow (2 * s + i + k - d)
    (2 * d - i - k - 2 * s)).const_mul (((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) *
      (-1) ^ (d - i - s))

/-- `√(x / n) n = √(n x)` for `x ≥ 0`. -/
private theorem sqrt_div_mul_self {x : ℝ} (hx : 0 ≤ x) (n : ℝ) :
    Real.sqrt (x / n) * n = Real.sqrt (n * x) := by
  rw [Real.sqrt_div hx, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt, ← Real.sqrt_mul hx,
    mul_comm]

/-- The coefficient sum of `hasDerivAt_wignerSmallD_zero_sum` on the subdiagonal `i = k + 1`. -/
private theorem wignerSmallD_deriv_sum_succ_left {d k : ℕ} (hk : k + 1 ≤ d) :
    Real.sqrt (((k + 1).factorial * (d - (k + 1)).factorial : ℕ) /
          (k.factorial * (d - k).factorial : ℕ)) *
        ∑ s ∈ range (d - (k + 1) + 1), ((k.choose (d - (k + 1) - s) * (d - k).choose s : ℕ) : ℝ) *
          (-1) ^ (d - (k + 1) - s) * (if 2 * d - (k + 1) - k - 2 * s = 1 then 1 / 2 else 0) =
      1 / 2 * Real.sqrt ((d - k : ℕ) * ((k : ℝ) + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h₁ : k + 1 + n - (k + 1) = n := by omega
  have h₂ : k + 1 + n - k = n + 1 := by omega
  rw [h₁, h₂, Finset.sum_eq_single n]
  · rw [ite_eq_left (by omega), Nat.sub_self, Nat.choose_zero_right, Nat.choose_succ_self_right,
      Nat.factorial_succ, Nat.factorial_succ]
    have hr : (((k + 1) * k.factorial * n.factorial : ℕ) : ℝ) /
        ((k.factorial * ((n + 1) * n.factorial) : ℕ) : ℝ) = ((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hr, ← sqrt_div_mul_self (by positivity)]
    push_cast
    ring
  · intro s hs hsn
    rw [ite_eq_right (by have := mem_range.mp hs; omega), mul_zero]
  · exact fun h ↦ absurd (self_mem_range_succ n) h

/-- The coefficient sum of `hasDerivAt_wignerSmallD_zero_sum` on the superdiagonal
`k = i + 1`. -/
private theorem wignerSmallD_deriv_sum_succ_right {d i : ℕ} (hi : i + 1 ≤ d) :
    Real.sqrt ((i.factorial * (d - i).factorial : ℕ) /
          ((i + 1).factorial * (d - (i + 1)).factorial : ℕ)) *
        ∑ s ∈ range (d - i + 1), (((i + 1).choose (d - i - s) * (d - (i + 1)).choose s : ℕ) : ℝ) *
          (-1) ^ (d - i - s) * (if 2 * d - i - (i + 1) - 2 * s = 1 then 1 / 2 else 0) =
      -(1 / 2 * Real.sqrt (((i + 1 : ℕ) : ℝ) * (d - (i + 1) + 1 : ℕ))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h₁ : i + 1 + n - (i + 1) = n := by omega
  have h₂ : i + 1 + n - i = n + 1 := by omega
  rw [h₁, h₂, Finset.sum_eq_single n]
  · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.choose_one_right, Nat.choose_self,
      Nat.factorial_succ, Nat.factorial_succ]
    have hr : ((i.factorial * ((n + 1) * n.factorial) : ℕ) : ℝ) /
        (((i + 1) * i.factorial * n.factorial : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hr, ← sqrt_div_mul_self (by positivity)]
    push_cast
    ring
  · intro s hs hsn
    rw [ite_eq_right (by have := mem_range.mp hs; omega), mul_zero]
  · exact fun h ↦ absurd (mem_range.mpr (by omega)) h

/-- For admissible indices, the coefficient sum of `hasDerivAt_wignerSmallD_zero_sum` vanishes
off the two neighbouring diagonals. -/
private theorem wignerSmallD_deriv_sum_eq_zero {d i k : ℕ} (hi : i ≤ d) (hk : k ≤ d)
    (h₁ : i + 1 ≠ k) (h₂ : i ≠ k + 1) :
    ∑ s ∈ range (d - i + 1), ((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) *
      (-1) ^ (d - i - s) * (if 2 * d - i - k - 2 * s = 1 then 1 / 2 else 0) = 0 := by
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  by_cases hc : 2 * d - i - k - 2 * s = 1
  · rw [Nat.choose_eq_zero_of_lt (show d - k < s by omega), mul_zero, Nat.cast_zero, zero_mul,
      zero_mul]
  · rw [ite_eq_right hc, mul_zero]

/-- **The derivative of `d^j` at the identity.** For admissible indices `i, k ≤ d`, the
derivative of `β ↦ d^j_{m'm}(β)` at `β = 0` is `-(1 / 2) √(k (d - k + 1))` if `i + 1 = k`,
`(1 / 2) √((d - k) (k + 1))` if `i = k + 1`, and `0` otherwise: the entries of `i J_y`. -/
theorem hasDerivAt_wignerSmallD_zero {d i k : ℕ} (hi : i ≤ d) (hk : k ≤ d) :
    HasDerivAt (wignerSmallD d i k)
      (if i + 1 = k then -(1 / 2 * Real.sqrt ((k : ℝ) * (d - k + 1 : ℕ)))
        else if i = k + 1 then 1 / 2 * Real.sqrt ((d - k : ℕ) * ((k : ℝ) + 1)) else 0) 0 := by
  refine (hasDerivAt_wignerSmallD_zero_sum hi hk).congr_deriv ?_
  split_ifs with h₁ h₂
  · subst h₁
    exact wignerSmallD_deriv_sum_succ_right hk
  · subst h₂
    exact wignerSmallD_deriv_sum_succ_left hi
  · rw [wignerSmallD_deriv_sum_eq_zero hi hk h₁ h₂, mul_zero]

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

/-! ### The infinitesimal operators -/

/-- **Differentiating the group law.** If the matrix elements along a curve `γ` in `SU(2)` have
derivatives `L μ k` at `x`, then the matrix elements along `g * γ` have the derivatives
`∑ μ, D_{iμ}(g) L μ k`. -/
theorem hasDerivAt_matrixElement_mul_of_hasDerivAt {γ : ℝ → SU2} {x : ℝ}
    {L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (h : ∀ μ k, HasDerivAt (fun t ↦ matrixElement d μ k (γ t)) (L μ k) x)
    (i k : Fin (d + 1)) (g : SU2) :
    HasDerivAt (fun t ↦ matrixElement d i k (g * γ t)) (∑ μ, matrixElement d i μ g * L μ k) x := by
  simp only [matrixElement_mul]
  exact HasDerivAt.fun_sum fun μ _ ↦ (h μ k).const_mul _

/-- The derivative at `0` of the matrix elements along `eulerMiddle t = exp(itJ_y)` is the matrix
of `i J_y`. -/
theorem hasDerivAt_matrixElement_eulerMiddle (i k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ matrixElement d i k (eulerMiddle t)) (lieMatrixY d i k) 0 := by
  simp only [matrixElement_eulerMiddle]
  refine (hasDerivAt_wignerSmallD_zero (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ k.isLt)).ofReal_comp.congr_deriv ?_
  rw [lieMatrixY_apply]
  split_ifs <;> simp

/-- The matrix of `i J_x` is the matrix of `i J_y` conjugated by the diagonal matrix of the
phases `e^{i m π / 2}`. -/
private theorem exp_mul_lieMatrixY_mul_exp (i k : Fin (d + 1)) :
    exp (I * (magneticWeight d i * (π / 2 : ℝ))) * lieMatrixY d i k *
        exp (I * (magneticWeight d k * (-(π / 2) : ℝ))) = lieMatrixX d i k := by
  have hI : exp ((π / 2 : ℂ) * I) = I := exp_pi_div_two_mul_I
  have hphase : exp (I * (magneticWeight d i * (π / 2 : ℝ))) *
      exp (I * (magneticWeight d k * (-(π / 2) : ℝ))) =
        exp ((((i : ℕ) : ℂ) - (k : ℕ)) * ((π / 2 : ℂ) * I)) := by
    rw [← exp_add, magneticWeight_def, magneticWeight_def]
    congr 1
    push_cast
    ring
  rw [mul_right_comm, hphase, lieMatrixY_apply, lieMatrixX_apply]
  split_ifs with h₁ h₂
  · have h : (((i : ℕ) : ℂ) - (k : ℕ)) = -1 := by
      rw [← h₁]
      push_cast
      ring
    rw [h, neg_one_mul, exp_neg, hI, inv_I]
    ring
  · have h : (((i : ℕ) : ℂ) - (k : ℕ)) = 1 := by
      rw [h₂]
      push_cast
      ring
    rw [h, one_mul, hI]
    ring
  · rw [mul_zero]

/-- The derivative at `0` of the matrix elements along `eulerMiddleX t = exp(itJ_x)` is the
matrix of `i J_x`. -/
theorem hasDerivAt_matrixElement_eulerMiddleX (i k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ matrixElement d i k (eulerMiddleX t)) (lieMatrixX d i k) 0 := by
  simp only [eulerMiddleX_eq_euler, matrixElement_euler]
  rw [← exp_mul_lieMatrixY_mul_exp]
  simp only [← matrixElement_eulerMiddle]
  exact ((hasDerivAt_matrixElement_eulerMiddle d i k).const_mul _).mul_const _

/-- The derivative at `0` of the matrix elements along `torusExp (t / 2) = exp(itJ_z)` is the
matrix of `i J_z`. -/
theorem hasDerivAt_matrixElement_torusExp (i k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ matrixElement d i k (torusExp (t / 2))) (lieMatrixZ d i k) 0 := by
  simp only [matrixElement_torusExp, lieMatrixZ_def]
  by_cases h : i = k
  · subst h
    simp only [ite_true, Matrix.diagonal_apply_eq]
    have hg : HasDerivAt (fun t : ℝ ↦ 2 * (magneticWeight d i : ℂ) * ((t / 2 : ℝ) : ℂ) * I)
        (I * magneticWeight d i) 0 := by
      refine ((((hasDerivAt_id' (0 : ℝ)).div_const 2).ofReal_comp.const_mul
        (2 * (magneticWeight d i : ℂ))).mul_const I).congr_deriv ?_
      push_cast
      ring
    refine hg.cexp.congr_deriv ?_
    simp
  · simp only [h, ite_false, Matrix.diagonal_apply_ne _ h]
    exact hasDerivAt_const _ _

/-- **The infinitesimal operator along `eulerMiddleX t = exp(itJ_x)`**: the right derivative of
`D(g)` at `t = 0` is `D(g)` times the matrix of `i J_x`. -/
theorem hasDerivAt_matrixElement_mul_eulerMiddleX (i k : Fin (d + 1)) (g : SU2) :
    HasDerivAt (fun t ↦ matrixElement d i k (g * eulerMiddleX t))
      (∑ μ, matrixElement d i μ g * lieMatrixX d μ k) 0 :=
  hasDerivAt_matrixElement_mul_of_hasDerivAt d (hasDerivAt_matrixElement_eulerMiddleX d) i k g

/-- **The infinitesimal operator along `eulerMiddle t = exp(itJ_y)`**: the right derivative of
`D(g)` at `t = 0` is `D(g)` times the matrix of `i J_y`. -/
theorem hasDerivAt_matrixElement_mul_eulerMiddle (i k : Fin (d + 1)) (g : SU2) :
    HasDerivAt (fun t ↦ matrixElement d i k (g * eulerMiddle t))
      (∑ μ, matrixElement d i μ g * lieMatrixY d μ k) 0 :=
  hasDerivAt_matrixElement_mul_of_hasDerivAt d (hasDerivAt_matrixElement_eulerMiddle d) i k g

/-- **The infinitesimal operator along `torusExp (t / 2) = exp(itJ_z)`**: the right derivative
of `D(g)` at `t = 0` is `D(g)` times the matrix of `i J_z`. -/
theorem hasDerivAt_matrixElement_mul_torusExp (i k : Fin (d + 1)) (g : SU2) :
    HasDerivAt (fun t ↦ matrixElement d i k (g * torusExp (t / 2)))
      (∑ μ, matrixElement d i μ g * lieMatrixZ d μ k) 0 :=
  hasDerivAt_matrixElement_mul_of_hasDerivAt d (hasDerivAt_matrixElement_torusExp d) i k g

end TauCeti.SU2
