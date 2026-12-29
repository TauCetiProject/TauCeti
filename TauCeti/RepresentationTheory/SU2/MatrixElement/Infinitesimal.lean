/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Derivative

/-!
# Infinitesimal operators of the irreducible representations of `SU(2)`

In the weight basis `e_0, …, e_d` of the irreducible representation of `SU(2)` of dimension
`d + 1` (spin `j = d / 2`, magnetic number `m = i - d / 2` at index `i`), the angular momentum
operators act by `J_z e_m = m e_m` and `J_± e_m = √((j ∓ m) (j ± m + 1)) e_{m ± 1}`, with
`J_± = J_x ± i J_y`. This file defines the matrices of `i J_x`, `i J_y` and `i J_z`, proves their
commutation relations and the value of the Casimir operator, and identifies them as the
derivatives at the identity of the matrix elements `TauCeti.SU2.matrixElement` along the three
one-parameter subgroups `exp(itJ_x)`, `exp(itJ_y)` and `exp(itJ_z)`. Differentiating the group
law then gives the left and right derivatives at every point of the group.

The commutators are computed from the ladder matrices: `J₊ J₋` and `J₋ J₊` are diagonal, and
`J_z` shifts the ladder matrices by `± 1`. The derivative along `exp(itJ_y)` is the derivative
at `0` of the Wigner function `d^j_{m'm}`, computed from its explicit sum, in which at most one
term has a nonzero derivative at `0`; the derivative along `exp(itJ_x)` follows by conjugating
with the diagonal torus, since `exp(itJ_x) = exp(i(π/2)J_z) exp(itJ_y) exp(-i(π/2)J_z)`.

## Main definitions

* `TauCeti.SU2.lieMatrixX`, `TauCeti.SU2.lieMatrixY`, `TauCeti.SU2.lieMatrixZ`: the matrices of
  `i J_x`, `i J_y`, `i J_z`.
* `TauCeti.SU2.raisingMatrix`, `TauCeti.SU2.loweringMatrix`: the matrices of `J₊` and `J₋`.

## Main results

* `TauCeti.SU2.lieMatrixX_eq`, `TauCeti.SU2.lieMatrixY_eq`, `TauCeti.SU2.raisingMatrix_eq`,
  `TauCeti.SU2.loweringMatrix_eq`: the relations `i J_x = (i / 2) (J₋ + J₊)`,
  `i J_y = (1 / 2) (J₊ - J₋)` and `J_± = J_x ± i J_y`.
* `TauCeti.SU2.loweringMatrix_eq_submatrix`: `J₋` is `J₊` with the order of the basis reversed.
* `TauCeti.SU2.commutator_lieMatrixX_lieMatrixY`, `TauCeti.SU2.commutator_lieMatrixY_lieMatrixZ`,
  `TauCeti.SU2.commutator_lieMatrixZ_lieMatrixX`: the commutation relations.
* `TauCeti.SU2.casimir_lieMatrix`: the Casimir operator is the scalar `-j (j + 1)`.
* `TauCeti.SU2.hasDerivAt_matrixElement_mul_of_hasDerivAt`,
  `TauCeti.SU2.hasDerivAt_matrixElement_mul_left_of_hasDerivAt`: translation of a curve with
  matrix derivative `L` gives derivatives `D(g) L` and `L D(g)`, respectively.
* `TauCeti.SU2.hasDerivAt_matrixElement_mul_eulerMiddleX`,
  `TauCeti.SU2.hasDerivAt_matrixElement_mul_eulerMiddle`,
  `TauCeti.SU2.hasDerivAt_matrixElement_mul_torusExp`: the right derivatives of the matrix
  elements at a point `g` of the group, as `D(g)` times the matrices above.
* `TauCeti.SU2.hasDerivAt_matrixElement_eulerMiddle_sum_mul_lieMatrixY`,
  `TauCeti.SU2.hasDerivAt_matrixElement_eulerMiddle_sum_lieMatrixY_mul`: along the one-parameter
  subgroup `eulerMiddle t = exp(itJ_y)` the matrix elements solve `D' = D (i J_y) = (i J_y) D`
  at every `t`.
* `TauCeti.SU2.hasDerivAt_repMatrix_eulerMiddle_apply`,
  `TauCeti.SU2.hasDerivAt_repMatrix_eulerMiddle_neg_apply`: the same in matrix form, for
  `D(eulerMiddle t)` and `D(eulerMiddle (-t))`.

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

/-- The two scalars `-i (i / 2)` and `-i i (1 / 2)` met in `raisingMatrix_eq` and
`loweringMatrix_eq` are both `1 / 2`. -/
private theorem neg_I_mul_I_div_two : -I * (I / 2) = 1 / 2 ∧ -I * I * (1 / 2) = (1 / 2 : ℂ) :=
  ⟨by linear_combination (-(1 / 2 : ℂ)) * I_mul_I, by linear_combination (-(1 / 2 : ℂ)) * I_mul_I⟩

/-- **The raising operator** `J₊ = J_x + i J_y = -i (i J_x + i (i J_y))`. -/
theorem raisingMatrix_eq :
    raisingMatrix d = -I • (lieMatrixX d + I • lieMatrixY d) := by
  rw [lieMatrixX_eq, lieMatrixY_eq, smul_add, smul_smul, smul_smul, smul_smul,
    neg_I_mul_I_div_two.1, neg_I_mul_I_div_two.2]
  module

/-- **The lowering operator** `J₋ = J_x - i J_y = -i (i J_x - i (i J_y))`. -/
theorem loweringMatrix_eq :
    loweringMatrix d = -I • (lieMatrixX d - I • lieMatrixY d) := by
  rw [lieMatrixX_eq, lieMatrixY_eq, smul_sub, smul_smul, smul_smul, smul_smul,
    neg_I_mul_I_div_two.1, neg_I_mul_I_div_two.2]
  module

/-- The surviving entry of the ladder products:
`√((d - k) (k + 1)) √((k + 1) (d - (k + 1) + 1)) = (k + 1) (d - k)`. -/
private theorem sqrt_mul_sqrt_ladder (d k : ℕ) :
    √(((d - k : ℕ) : ℝ) * ((k : ℝ) + 1)) * √(((k + 1 : ℕ) : ℝ) * ((d - (k + 1) + 1 : ℕ) : ℝ)) =
      ((k : ℝ) + 1) * (d - k : ℕ) := by
  rcases lt_or_ge k d with hk | hk
  · rw [show d - (k + 1) + 1 = d - k by omega, Nat.cast_add_one, mul_comm ((k : ℝ) + 1),
      Real.mul_self_sqrt (by positivity)]
  · simp [Nat.sub_eq_zero_of_le hk]

/-- `J₊ J₋` is diagonal, with entries `k (d - k + 1) = (j + m) (j - m + 1)`. -/
theorem raisingMatrix_mul_loweringMatrix :
    raisingMatrix d * loweringMatrix d =
      Matrix.diagonal fun k : Fin (d + 1) ↦ ((k : ℕ) * (d - k + 1 : ℕ) : ℂ) := by
  ext ⟨k, hk⟩ j
  simp only [Matrix.mul_apply, raisingMatrix_apply, loweringMatrix_apply, Matrix.diagonal_apply]
  rcases k with _ | k
  · simp
  · have hk₀ : k < d + 1 := by omega
    have hμ (μ : Fin (d + 1)) : k + 1 = (μ : ℕ) + 1 ↔ μ = ⟨k, hk₀⟩ := by
      simp [Fin.ext_iff, eq_comm]
    simp only [hμ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hj : (⟨k + 1, hk⟩ : Fin (d + 1)) = j
    · subst j
      simp only [ite_true, ← ofReal_mul, sqrt_mul_sqrt_ladder]
      rw [show d - (k + 1) + 1 = d - k by omega]
      push_cast
      ring
    · simp only [Fin.ext_iff] at hj
      simp [hj, Fin.ext_iff]

/-- `J₋ J₊` is diagonal, with entries `(k + 1) (d - k) = (j - m) (j + m + 1)`. -/
theorem loweringMatrix_mul_raisingMatrix :
    loweringMatrix d * raisingMatrix d =
      Matrix.diagonal fun k : Fin (d + 1) ↦ (((k : ℕ) + 1) * (d - k : ℕ) : ℂ) := by
  ext k j
  simp only [Matrix.mul_apply, loweringMatrix_apply, raisingMatrix_apply, Matrix.diagonal_apply]
  by_cases hk : (k : ℕ) < d
  · have hk₁ : (k : ℕ) + 1 < d + 1 := by omega
    have hμ (μ : Fin (d + 1)) : (k : ℕ) + 1 = μ ↔ μ = ⟨(k : ℕ) + 1, hk₁⟩ := by
      simp [Fin.ext_iff, eq_comm]
    simp only [hμ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hj : k = j
    · subst j
      simp only [ite_true, ← ofReal_mul]
      rw [mul_comm, sqrt_mul_sqrt_ladder]
      push_cast
      ring
    · simp only [Fin.ext_iff] at hj
      simp [hj, Fin.ext_iff]
  · have hμ (μ : Fin (d + 1)) : (k : ℕ) + 1 ≠ μ := by have := μ.isLt; omega
    simp [hμ, Nat.sub_eq_zero_of_le (by omega : d ≤ (k : ℕ))]

/-- `[i J_z, J₊] = i J₊`: the raising operator raises the weight by one. -/
theorem commutator_lieMatrixZ_raisingMatrix :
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
theorem commutator_lieMatrixZ_loweringMatrix :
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
  rw [h, loweringMatrix_mul_raisingMatrix, raisingMatrix_mul_loweringMatrix]
  ext k j
  simp only [lieMatrixZ_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hkj : k = j
  · subst j
    have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
    simp only [ite_true, magneticWeight_def]
    push_cast [Nat.cast_sub hk]
    ring
  · simp [hkj]

/-- **The commutation relation** `[i J_y, i J_z] = -i J_x`. -/
theorem commutator_lieMatrixY_lieMatrixZ :
    lieMatrixY d * lieMatrixZ d - lieMatrixZ d * lieMatrixY d = -lieMatrixX d := by
  rw [lieMatrixX_eq, lieMatrixY_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul,
    eq_add_of_sub_eq (commutator_lieMatrixZ_raisingMatrix d),
    eq_add_of_sub_eq (commutator_lieMatrixZ_loweringMatrix d)]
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
  rw [h, commutator_lieMatrixZ_loweringMatrix, commutator_lieMatrixZ_raisingMatrix, lieMatrixY_eq]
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
  rw [h, loweringMatrix_mul_raisingMatrix, raisingMatrix_mul_loweringMatrix]
  ext k j
  simp only [lieMatrixZ_def, Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hkj : k = j
  · subst j
    have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
    simp only [ite_true, mul_one, magneticWeight_def]
    push_cast [Nat.cast_sub hk]
    linear_combination ((k : ℂ) - d / 2) ^ 2 * I_mul_I
  · simp [hkj]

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

/-- Differentiating the group law with the curve in the first factor gives `L D(g)`. -/
theorem hasDerivAt_matrixElement_mul_left_of_hasDerivAt {Y : ℝ → SU2}
    {L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {x : ℝ}
    (h : ∀ i k, HasDerivAt (fun t ↦ matrixElement d i k (Y t)) (L i k) x)
    (i k : Fin (d + 1)) (g : SU2) :
    HasDerivAt (fun t ↦ matrixElement d i k (Y t * g))
      (∑ μ, L i μ * matrixElement d μ k g) x := by
  simp only [matrixElement_mul]
  exact HasDerivAt.fun_sum fun μ _ ↦ (h i μ).mul_const _

/-- The derivative at `0` of the matrix elements along `eulerMiddle t = exp(itJ_y)` is the matrix
of `i J_y`. -/
theorem hasDerivAt_matrixElement_eulerMiddle (i k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ matrixElement d i k (eulerMiddle t)) (lieMatrixY d i k) 0 := by
  simp only [matrixElement_eulerMiddle]
  refine (hasDerivAt_wignerSmallD_zero (Nat.le_of_lt_succ k.isLt)).ofReal_comp.congr_deriv ?_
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

/-- **The matrix elements along `eulerMiddle t = exp(itJ_y)`** solve the linear equation
`D' = D (i J_y)` at every `t`. -/
theorem hasDerivAt_matrixElement_eulerMiddle_sum_mul_lieMatrixY (i k : Fin (d + 1)) (s : ℝ) :
    HasDerivAt (fun t ↦ matrixElement d i k (eulerMiddle t))
      (∑ μ, matrixElement d i μ (eulerMiddle s) * lieMatrixY d μ k) s := by
  have h := hasDerivAt_matrixElement_mul_eulerMiddle d i k (eulerMiddle s)
  simp only [← eulerMiddle_add] at h
  convert HasDerivAt.comp_const_add (-s) s (by rwa [neg_add_cancel]) using 3
  rw [add_neg_cancel_left]

/-- **The matrix elements along `eulerMiddle t = exp(itJ_y)`** also solve the linear equation
`D' = (i J_y) D` at every `t`, the one-parameter subgroup being commutative. -/
theorem hasDerivAt_matrixElement_eulerMiddle_sum_lieMatrixY_mul (i k : Fin (d + 1)) (s : ℝ) :
    HasDerivAt (fun t ↦ matrixElement d i k (eulerMiddle t))
      (∑ μ, lieMatrixY d i μ * matrixElement d μ k (eulerMiddle s)) s := by
  have h := hasDerivAt_matrixElement_mul_left_of_hasDerivAt d
    (hasDerivAt_matrixElement_eulerMiddle d) i k (eulerMiddle s)
  simp only [← eulerMiddle_add, add_comm _ s] at h
  convert HasDerivAt.comp_const_add (-s) s (by rwa [neg_add_cancel]) using 3
  rw [add_neg_cancel_left]

/-- **The matrix `D(eulerMiddle t)` solves `D' = D (i J_y)`**, entrywise. -/
theorem hasDerivAt_repMatrix_eulerMiddle_apply (i k : Fin (d + 1)) (s : ℝ) :
    HasDerivAt (fun t ↦ repMatrix d (eulerMiddle t) i k)
      ((repMatrix d (eulerMiddle s) * lieMatrixY d) i k) s := by
  simpa only [repMatrix_apply, Matrix.mul_apply] using
    hasDerivAt_matrixElement_eulerMiddle_sum_mul_lieMatrixY d i k s

/-- **The matrix `D(eulerMiddle (-t))` solves `D' = -(i J_y) D`**, entrywise. -/
theorem hasDerivAt_repMatrix_eulerMiddle_neg_apply (i k : Fin (d + 1)) (s : ℝ) :
    HasDerivAt (fun t ↦ repMatrix d (eulerMiddle (-t)) i k)
      ((-(lieMatrixY d * repMatrix d (eulerMiddle (-s)))) i k) s := by
  convert (hasDerivAt_matrixElement_eulerMiddle_sum_lieMatrixY_mul d i k (-s)).scomp s
    (hasDerivAt_neg s) using 1
  · ext t
    simp only [Function.comp_apply, repMatrix_apply]
  · simp only [Matrix.neg_apply, Matrix.mul_apply, repMatrix_apply, neg_one_smul]

/-! ### Sums against the ladder matrices -/

/-- Row sums against the raising matrix: `Σ_j (J₊)_{kj} X_j = √(k (d + 1 - k)) X_{k-1}`, for a
sequence `X` indexed by natural numbers; both sides are `0` at `k = 0`. -/
theorem sum_raisingMatrix_mul (X : ℕ → ℂ) (k : Fin (d + 1)) :
    ∑ j : Fin (d + 1), raisingMatrix d k j * X j =
      Real.sqrt (((k : ℕ) * (d + 1 - k) : ℕ) : ℝ) * X (k - 1) := by
  obtain ⟨_ | k, hk⟩ := k
  · simp [raisingMatrix_apply]
  · rw [Fintype.sum_eq_single ⟨k, by omega⟩ fun j hj ↦ ?_]
    · simp only [raisingMatrix_apply, ite_true, Nat.add_sub_cancel,
        show d + 1 - (k + 1) = d - k by omega]
      push_cast
      ring_nf
    · rw [raisingMatrix_apply,
        ite_eq_right fun h ↦ (hj (Fin.ext (Nat.add_right_cancel h).symm)).elim, zero_mul]

/-- Column sums against the raising matrix: `Σ_k X_k (J₊)_{ki} = √((i + 1) (d - i)) X_{i+1}`,
for a sequence `X` indexed by natural numbers; both sides are `0` at `i = d`. -/
theorem sum_mul_raisingMatrix (X : ℕ → ℂ) (i : Fin (d + 1)) :
    ∑ k : Fin (d + 1), X k * raisingMatrix d k i =
      Real.sqrt ((((i : ℕ) + 1) * (d - i) : ℕ) : ℝ) * X (i + 1) := by
  rcases lt_or_ge (i : ℕ) d with hi | hi
  · rw [Fintype.sum_eq_single ⟨i + 1, by omega⟩ fun j hj ↦ ?_]
    · simp only [raisingMatrix_apply, ite_true]
      push_cast
      ring_nf
    · rw [raisingMatrix_apply, ite_eq_right fun h ↦ (hj (Fin.ext h)).elim, mul_zero]
  · rw [Nat.sub_eq_zero_of_le hi]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans (by simp)
    rw [raisingMatrix_apply, ite_eq_right fun h ↦ absurd h (by omega), mul_zero]

/-- Column sums against the lowering matrix: `Σ_k X_k (J₋)_{ki} = √(i (d + 1 - i)) X_{i-1}`,
for a sequence `X` indexed by natural numbers; both sides are `0` at `i = 0`. -/
theorem sum_mul_loweringMatrix (X : ℕ → ℂ) (i : Fin (d + 1)) :
    ∑ k : Fin (d + 1), X k * loweringMatrix d k i =
      Real.sqrt (((i : ℕ) * (d + 1 - i) : ℕ) : ℝ) * X (i - 1) := by
  obtain ⟨_ | i, hi⟩ := i
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (by simp)
    rw [loweringMatrix_apply, ite_eq_right fun h ↦ absurd h (by simp), mul_zero]
  · rw [Fintype.sum_eq_single ⟨i, by omega⟩ fun k hk ↦ ?_]
    · simp only [loweringMatrix_apply, ite_true, Nat.add_sub_cancel,
        show d - (i + 1) + 1 = d + 1 - (i + 1) by omega]
      push_cast
      ring_nf
    · rw [loweringMatrix_apply,
        ite_eq_right fun h ↦ (hk (Fin.ext (Nat.add_right_cancel h))).elim, mul_zero]

/-- Column sums against the matrix of `i J_x`:
`Σ_μ X_μ (i J_x)_{μk} = (i / 2) (√(k (d + 1 - k)) X_{k-1} + √((k + 1) (d - k)) X_{k+1})`. -/
theorem sum_mul_lieMatrixX (X : ℕ → ℂ) (k : Fin (d + 1)) :
    ∑ μ : Fin (d + 1), X μ * lieMatrixX d μ k =
      I / 2 * (Real.sqrt (((k : ℕ) * (d + 1 - k) : ℕ) : ℝ) * X (k - 1) +
        Real.sqrt ((((k : ℕ) + 1) * (d - k) : ℕ) : ℝ) * X (k + 1)) := by
  simp only [lieMatrixX_eq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, mul_left_comm (X _) (I / 2), ← Finset.mul_sum,
    sum_mul_loweringMatrix, sum_mul_raisingMatrix]

/-- Column sums against the matrix of `i J_y`:
`Σ_μ X_μ (i J_y)_{μk} = (1 / 2) (√((k + 1) (d - k)) X_{k+1} - √(k (d + 1 - k)) X_{k-1})`. -/
theorem sum_mul_lieMatrixY (X : ℕ → ℂ) (k : Fin (d + 1)) :
    ∑ μ : Fin (d + 1), X μ * lieMatrixY d μ k =
      1 / 2 * (Real.sqrt ((((k : ℕ) + 1) * (d - k) : ℕ) : ℝ) * X (k + 1) -
        Real.sqrt (((k : ℕ) * (d + 1 - k) : ℕ) : ℝ) * X (k - 1)) := by
  simp only [lieMatrixY_eq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, mul_left_comm (X _) (1 / 2 : ℂ), ← Finset.mul_sum,
    sum_mul_loweringMatrix, sum_mul_raisingMatrix]

/-- The lowering matrix is the raising matrix with the order of the basis reversed. -/
theorem loweringMatrix_eq_submatrix :
    loweringMatrix d = (raisingMatrix d).submatrix Fin.revPerm Fin.revPerm := by
  ext k j
  have hk := k.isLt
  have hj := j.isLt
  simp only [loweringMatrix_apply, Matrix.submatrix_apply, Fin.revPerm_apply, raisingMatrix_apply,
    Fin.val_rev]
  by_cases h : (k : ℕ) + 1 = j
  · rw [ite_eq_left h, ite_eq_left (by omega), show d - (d + 1 - (j + 1)) = j by omega,
      show d + 1 - (j + 1) = d - j by omega]
    push_cast
    ring_nf
  · rw [ite_eq_right h, ite_eq_right (by omega)]

end TauCeti.SU2
