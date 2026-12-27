/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.MatrixElement.Infinitesimal
import TauCeti.Analysis.Calculus.Deriv.Matrix

/-!
# The recurrences and the differential equation of Wigner's small `d`-functions

Edmonds's reduced matrix elements `d^j_{m'm}(β) = TauCeti.SU2.wignerSmallD d i k β`, with
`j = d / 2`, `m' = i - j` and `m = k - j`, satisfy two first-order recurrences in the column
index and a second-order differential equation in `β`:

* `d/dβ d_{m'm} = ½ (√((j - m) (j + m + 1)) d_{m',m+1} - √((j + m) (j - m + 1)) d_{m',m-1})`;
* `m' d_{m'm} = m cos β d_{m'm} + ½ sin β (√((j + m) (j - m + 1)) d_{m',m-1} +
  √((j - m) (j + m + 1)) d_{m',m+1})`;
* `d'' + cot β d' - (m'² + m² - 2 m' m cos β) / sin² β · d = -j (j + 1) d` where `sin β ≠ 0`.

For `m = 0` the differential equation is the associated Legendre equation in `cos β`, of which
`d^l_{m'0}` is a solution (Edmonds (2.5.9) and (4.1.24)). All statements hold for every real
`β` (the last one where `sin β ≠ 0`) and for all natural indices, both sides vanishing when an
index exceeds `d`.

The first recurrence is the entrywise form of `D' = D (i J_y)` for the matrix `D = d(β)`. The
second is the entrywise form of `(i J_z) D = D (cos β (i J_z) + sin β (i J_x))`, which holds
because `D(β) (cos β (i J_z) + sin β (i J_x)) D(-β)` has derivative zero, by the commutation
relations, and equals `i J_z` at `β = 0`. The differential equation then follows from the
Casimir relation `(i J_x)² + (i J_y)² + (i J_z)² = -j (j + 1)`, without any further analysis.

## Main results

* `TauCeti.SU2.hasDerivAt_wignerSmallD`, `TauCeti.SU2.deriv_wignerSmallD`: the first-order
  recurrence in the column index.
* `TauCeti.SU2.magneticWeight_mul_wignerSmallD`: the recurrence coming from `J_z`.
* `TauCeti.SU2.wignerSmallD_ode_mul_sin_sq`: the differential equation multiplied by `sin² β`,
  for every real `β`.
* `TauCeti.SU2.wignerSmallD_ode`: the differential equation wherever `sin β ≠ 0`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (2.5.9), p. 22, and (4.1.15), p. 57.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.7.2, pp. 334–335, and §6.7.5, p. 341.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984,
  (8.4.10)–(8.4.12), p. 297.
-/

public section

open Complex Finset Matrix
open scoped Real

namespace TauCeti.SU2

variable (d : ℕ)

/-! ### The matrix `d^j(β)` -/

/-- The matrix of Wigner's `d^j_{m'm}(β)`, with complex entries. -/
private noncomputable def smallDMatrix (β : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i k ↦ (wignerSmallD d i k β : ℂ)

private theorem smallDMatrix_apply (β : ℝ) (i k : Fin (d + 1)) :
    smallDMatrix d β i k = wignerSmallD d i k β := by
  rw [smallDMatrix, Matrix.of_apply]

private theorem smallDMatrix_add (β β' : ℝ) :
    smallDMatrix d (β + β') = smallDMatrix d β * smallDMatrix d β' := by
  ext i k
  simp only [smallDMatrix_apply, Matrix.mul_apply, ← matrixElement_eulerMiddle, eulerMiddle_add,
    matrixElement_mul]

private theorem smallDMatrix_zero : smallDMatrix d 0 = 1 := by
  ext i k
  rw [smallDMatrix_apply, ← matrixElement_eulerMiddle, eulerMiddle_zero, matrixElement_one,
    Matrix.one_apply]

/-- The entries of `d^j(β)` solve `D' = D (i J_y)`. -/
private theorem hasDerivAt_smallDMatrix (β : ℝ) (i k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ smallDMatrix d t i k) ((smallDMatrix d β * lieMatrixY d) i k) β := by
  simpa only [smallDMatrix_apply, Matrix.mul_apply, matrixElement_eulerMiddle] using
    hasDerivAt_matrixElement_eulerMiddle_sum_mul_lieMatrixY d i k β

/-- The entries of `d^j(β)` solve `D' = (i J_y) D`. -/
private theorem hasDerivAt_smallDMatrix' (β : ℝ) (i k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ smallDMatrix d t i k) ((lieMatrixY d * smallDMatrix d β) i k) β := by
  simpa only [smallDMatrix_apply, Matrix.mul_apply, matrixElement_eulerMiddle] using
    hasDerivAt_matrixElement_eulerMiddle_sum_lieMatrixY_mul d i k β

/-- The matrix of `i (cos t J_z + sin t J_x)`, the generator `i J_z` rotated by the angle `t`
about the `y`-axis. -/
private noncomputable def rotatedLieMatrix (t : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  (Real.cos t : ℂ) • lieMatrixZ d + (Real.sin t : ℂ) • lieMatrixX d

/-- The derivative of `rotatedLieMatrix` is `i (-sin t J_z + cos t J_x)`. -/
private theorem hasDerivAt_rotatedLieMatrix (s : ℝ) (i k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ rotatedLieMatrix d t i k)
      ((((-Real.sin s : ℝ) : ℂ) • lieMatrixZ d + (Real.cos s : ℂ) • lieMatrixX d) i k) s := by
  simp only [rotatedLieMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((Real.hasDerivAt_cos s).ofReal_comp.mul_const _).add
    ((Real.hasDerivAt_sin s).ofReal_comp.mul_const _)

/-- The derivative of `rotatedLieMatrix` is its commutator with `i J_y`:
`[i J_y, i (cos t J_z + sin t J_x)] + i (-sin t J_z + cos t J_x) = 0`. -/
private theorem commutator_lieMatrixY_rotatedLieMatrix (s : ℝ) :
    lieMatrixY d * rotatedLieMatrix d s - rotatedLieMatrix d s * lieMatrixY d +
      (((-Real.sin s : ℝ) : ℂ) • lieMatrixZ d + (Real.cos s : ℂ) • lieMatrixX d) = 0 := by
  have hYZ := sub_eq_zero.2 (commutator_lieMatrixY_lieMatrixZ d)
  have hXY := sub_eq_zero.2 (commutator_lieMatrixX_lieMatrixY d)
  simp only [rotatedLieMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  push_cast
  linear_combination (norm := module) (Real.cos s : ℂ) • hYZ - (Real.sin s : ℂ) • hXY

/-- The entries of `d(t) (i (cos t J_z + sin t J_x)) d(-t)` have derivative zero: the derivative
is `d(t) ([i J_y, G(t)] + G'(t)) d(-t)` for `G = rotatedLieMatrix d`. -/
private theorem hasDerivAt_smallDMatrix_mul_rotatedLieMatrix_mul (s : ℝ) (i k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ (smallDMatrix d t * rotatedLieMatrix d t * smallDMatrix d (-t)) i k)
      0 s := by
  have hN (i k : Fin (d + 1)) : HasDerivWithinAt (fun t ↦ smallDMatrix d (-t) i k)
      ((-(lieMatrixY d * smallDMatrix d (-s))) i k) Set.univ s := by
    rw [hasDerivWithinAt_univ, Matrix.neg_apply, ← neg_one_smul ℝ]
    exact (hasDerivAt_smallDMatrix' d (-s) i k).scomp s (hasDerivAt_neg s)
  have h := Matrix.hasDerivWithinAt_mul_of_entries
    (Matrix.hasDerivWithinAt_mul_of_entries
      (fun i k ↦ (hasDerivAt_smallDMatrix d s i k).hasDerivWithinAt)
      (fun i k ↦ (hasDerivAt_rotatedLieMatrix d s i k).hasDerivWithinAt)) hN i k
  rw [hasDerivWithinAt_univ] at h
  convert h using 1
  set G := rotatedLieMatrix d s
  set G' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    ((-Real.sin s : ℝ) : ℂ) • lieMatrixZ d + (Real.cos s : ℂ) • lieMatrixX d
  have hmat : (smallDMatrix d s * lieMatrixY d * G + smallDMatrix d s * G') *
        smallDMatrix d (-s) + smallDMatrix d s * G * -(lieMatrixY d * smallDMatrix d (-s)) =
      smallDMatrix d s * (lieMatrixY d * G - G * lieMatrixY d + G') * smallDMatrix d (-s) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    abel
  rw [hmat, commutator_lieMatrixY_rotatedLieMatrix, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.zero_apply]

/-- **Conjugation of `i J_z` by `d^j(β)`**: `(i J_z) d(β) = d(β) (cos β (i J_z) + sin β (i J_x))`,
the infinitesimal form of the rotation of the `z`-axis by the angle `β` about the `y`-axis. -/
private theorem lieMatrixZ_mul_smallDMatrix (β : ℝ) :
    lieMatrixZ d * smallDMatrix d β =
      smallDMatrix d β * ((Real.cos β : ℂ) • lieMatrixZ d + (Real.sin β : ℂ) • lieMatrixX d) := by
  have hF := hasDerivAt_smallDMatrix_mul_rotatedLieMatrix_mul d
  have hconst :
      smallDMatrix d β * rotatedLieMatrix d β * smallDMatrix d (-β) = lieMatrixZ d := by
    ext i k
    rw [is_const_of_deriv_eq_zero (fun t ↦ (hF t i k).differentiableAt) (fun t ↦ (hF t i k).deriv)
      β 0]
    simp [rotatedLieMatrix, smallDMatrix_zero]
  calc lieMatrixZ d * smallDMatrix d β
      = smallDMatrix d β * rotatedLieMatrix d β * (smallDMatrix d (-β) * smallDMatrix d β) := by
        rw [← Matrix.mul_assoc, hconst]
    _ = _ := by
        rw [← smallDMatrix_add, neg_add_cancel, smallDMatrix_zero, Matrix.mul_one, rotatedLieMatrix]

/-- The entries of `d(β) (i J_y)`, by the ladder action of `i J_y` on the columns. -/
private theorem smallDMatrix_mul_lieMatrixY_apply (β : ℝ) (i k : Fin (d + 1)) :
    (smallDMatrix d β * lieMatrixY d) i k =
      ((1 / 2 * (Real.sqrt ((((k : ℕ) + 1) * (d - k) : ℕ) : ℝ) * wignerSmallD d i (k + 1) β -
        Real.sqrt (((k : ℕ) * (d + 1 - k) : ℕ) : ℝ) * wignerSmallD d i (k - 1) β) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [smallDMatrix_apply]
  rw [sum_mul_lieMatrixY d (fun μ ↦ (wignerSmallD d i μ β : ℂ))]
  push_cast
  ring

/-- The entries of `d(β) (i J_x)`, by the ladder action of `i J_x` on the columns. -/
private theorem smallDMatrix_mul_lieMatrixX_apply (β : ℝ) (i k : Fin (d + 1)) :
    (smallDMatrix d β * lieMatrixX d) i k =
      I * ((1 / 2 * (Real.sqrt (((k : ℕ) * (d + 1 - k) : ℕ) : ℝ) * wignerSmallD d i (k - 1) β +
        Real.sqrt ((((k : ℕ) + 1) * (d - k) : ℕ) : ℝ) * wignerSmallD d i (k + 1) β) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [smallDMatrix_apply]
  rw [sum_mul_lieMatrixX d (fun μ ↦ (wignerSmallD d i μ β : ℂ))]
  push_cast
  ring

/-! ### The first-order recurrences -/

/-- **The first-order recurrence in the column index.** For every real `β`,
`d/dβ d_{m'm} = ½ (√((j - m) (j + m + 1)) d_{m',m+1} - √((j + m) (j - m + 1)) d_{m',m-1})`.
With `m = k - d / 2` the neighbours are the columns `k + 1` and `k - 1`; the coefficients
`√((k + 1) (d - k))` and `√(k (d + 1 - k))` vanish where a neighbour leaves `0, …, d`, and both
sides vanish when an index exceeds `d`. -/
theorem hasDerivAt_wignerSmallD (d i k : ℕ) (β : ℝ) :
    HasDerivAt (wignerSmallD d i k)
      (1 / 2 * (Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) * wignerSmallD d i (k + 1) β -
        Real.sqrt ((k * (d + 1 - k) : ℕ) : ℝ) * wignerSmallD d i (k - 1) β)) β := by
  by_cases hik : i ≤ d ∧ k ≤ d
  · have h := hasDerivAt_smallDMatrix d β ⟨i, by omega⟩ ⟨k, by omega⟩
    rw [smallDMatrix_mul_lieMatrixY_apply] at h
    simpa [Function.comp_def, smallDMatrix_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt β h
  · have h0 : wignerSmallD d i k = fun _ ↦ 0 := funext fun t ↦ by
      rcases not_and_or.1 hik with hi | hk
      · exact wignerSmallD_eq_zero_of_lt_left (by omega) k t
      · exact wignerSmallD_eq_zero_of_lt_right (by omega) i t
    rw [h0]
    convert hasDerivAt_const β (0 : ℝ) using 1
    rcases not_and_or.1 hik with hi | hk
    · simp [wignerSmallD_eq_zero_of_lt_left (Nat.lt_of_not_ge hi)]
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hk),
        Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt (Nat.lt_of_not_ge hk))]

/-- The derivative of `d^j_{m'm}`, by the first-order recurrence in the column index. -/
theorem deriv_wignerSmallD (d i k : ℕ) (β : ℝ) :
    deriv (wignerSmallD d i k) β =
      1 / 2 * (Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) * wignerSmallD d i (k + 1) β -
        Real.sqrt ((k * (d + 1 - k) : ℕ) : ℝ) * wignerSmallD d i (k - 1) β) :=
  (hasDerivAt_wignerSmallD d i k β).deriv

/-- **The recurrence from `J_z`.** For every real `β`,
`m' d_{m'm} = m cos β d_{m'm} + ½ sin β (√((j + m) (j - m + 1)) d_{m',m-1} +
√((j - m) (j + m + 1)) d_{m',m+1})`, the entry `(m', m)` of
`J_z d(β) = d(β) (cos β J_z + sin β J_x)`. -/
theorem magneticWeight_mul_wignerSmallD (d i k : ℕ) (β : ℝ) :
    magneticWeight d i * wignerSmallD d i k β =
      Real.cos β * magneticWeight d k * wignerSmallD d i k β +
        Real.sin β / 2 * (Real.sqrt ((k * (d + 1 - k) : ℕ) : ℝ) * wignerSmallD d i (k - 1) β +
          Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) * wignerSmallD d i (k + 1) β) := by
  by_cases hik : i ≤ d ∧ k ≤ d
  · have h := congrFun (congrFun (lieMatrixZ_mul_smallDMatrix d β) ⟨i, by omega⟩) ⟨k, by omega⟩
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, smallDMatrix_mul_lieMatrixX_apply, lieMatrixZ_def, Matrix.diagonal_mul,
      Matrix.mul_diagonal, smallDMatrix_apply, smul_eq_mul, smul_eq_mul] at h
    have h' : I * ((magneticWeight d i * wignerSmallD d i k β : ℝ) : ℂ) =
        I * ((Real.cos β * magneticWeight d k * wignerSmallD d i k β +
          Real.sin β / 2 * (Real.sqrt ((k * (d + 1 - k) : ℕ) : ℝ) * wignerSmallD d i (k - 1) β +
            Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) * wignerSmallD d i (k + 1) β) : ℝ) : ℂ) := by
      push_cast at h ⊢
      linear_combination h
    exact_mod_cast mul_left_cancel₀ I_ne_zero h'
  · rcases not_and_or.1 hik with hi | hk
    · simp [wignerSmallD_eq_zero_of_lt_left (Nat.lt_of_not_ge hi)]
    · simp [wignerSmallD_eq_zero_of_lt_right (Nat.lt_of_not_ge hk),
        Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hk),
        Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt (Nat.lt_of_not_ge hk))]

/-! ### The differential equation -/

/-- **The differential equation in matrix form.** With `D = d(β)`, `c = cos β`, `s = sin β`,
`s² D (i J_y)² + s c D (i J_y) = -j (j + 1) s² D - (i J_z)² D + 2 c (i J_z) D (i J_z) -
D (i J_z)²`. It follows from `(i J_z) D = D (c (i J_z) + s (i J_x))`, the commutator
`[i J_z, i J_x] = -i J_y` and the Casimir. -/
private theorem smallDMatrix_ode (β : ℝ) :
    ((Real.sin β : ℂ) ^ 2) • (smallDMatrix d β * lieMatrixY d * lieMatrixY d) +
        ((Real.sin β : ℂ) * Real.cos β) • (smallDMatrix d β * lieMatrixY d) =
      (-(((d : ℂ) / 2) * ((d : ℂ) / 2 + 1)) * (Real.sin β : ℂ) ^ 2) • smallDMatrix d β -
        lieMatrixZ d * lieMatrixZ d * smallDMatrix d β +
        (2 * (Real.cos β : ℂ)) • (lieMatrixZ d * smallDMatrix d β * lieMatrixZ d) -
        smallDMatrix d β * lieMatrixZ d * lieMatrixZ d := by
  set D := smallDMatrix d β
  set X := lieMatrixX d
  set Y := lieMatrixY d
  set Z := lieMatrixZ d
  set c : ℂ := (Real.cos β : ℂ) with hc_def
  set s : ℂ := (Real.sin β : ℂ) with hs_def
  have hR : Z * D = c • (D * Z) + s • (D * X) := by
    rw [lieMatrixZ_mul_smallDMatrix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have h1 : Z * Z * D = c • (Z * D * Z) + s • (Z * D * X) := by
    conv_lhs => rw [Matrix.mul_assoc, hR]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
  have h2 : Z * D * Z = c • (D * Z * Z) + s • (D * X * Z) := by
    rw [hR, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  have h3 : Z * D * X = c • (D * Z * X) + s • (D * X * X) := by
    rw [hR, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  have hZX : Z * X - X * Z = -Y := commutator_lieMatrixZ_lieMatrixX d
  have hc : D * Z * X = D * X * Z - D * Y := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub, eq_add_of_sub_eq hZX,
      neg_add_eq_sub]
  have hk : D * X * X + D * Y * Y + D * Z * Z = -(((d : ℂ) / 2) * ((d : ℂ) / 2 + 1)) • D := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_add, X, Y, Z, casimir_lieMatrix, Matrix.mul_smul,
      Matrix.mul_one]
  have hp : c ^ 2 + s ^ 2 = 1 := by
    rw [hc_def, hs_def]
    exact_mod_cast Real.cos_sq_add_sin_sq β
  linear_combination (norm := module) s ^ 2 • hk + s • h3 + h1 - c • h2 + (s * c) • hc -
    hp • (D * Z * Z)

/-- The second derivative of `d^j_{m'm}`, by the first-order recurrence applied twice. -/
theorem deriv_deriv_wignerSmallD (d i k : ℕ) (β : ℝ) :
    deriv (deriv (wignerSmallD d i k)) β =
      1 / 2 * (Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) * deriv (wignerSmallD d i (k + 1)) β -
        Real.sqrt ((k * (d + 1 - k) : ℕ) : ℝ) * deriv (wignerSmallD d i (k - 1)) β) := by
  rw [funext (deriv_wignerSmallD d i k)]
  exact ((((hasDerivAt_wignerSmallD d i (k + 1) β).differentiableAt.hasDerivAt.const_mul _).sub
    ((hasDerivAt_wignerSmallD d i (k - 1) β).differentiableAt.hasDerivAt.const_mul _)).const_mul
      _).deriv

/-- **The differential equation of `d^j_{m'm}`, multiplied by `sin² β`.** For every real `β`,
`sin² β d'' + sin β cos β d' - (m'² + m² - 2 m' m cos β) d = -j (j + 1) sin² β d`. -/
theorem wignerSmallD_ode_mul_sin_sq (d i k : ℕ) (β : ℝ) :
    Real.sin β ^ 2 * deriv (deriv (wignerSmallD d i k)) β +
        Real.sin β * Real.cos β * deriv (wignerSmallD d i k) β -
        (magneticWeight d i ^ 2 + magneticWeight d k ^ 2 -
          2 * magneticWeight d i * magneticWeight d k * Real.cos β) * wignerSmallD d i k β =
      -((d / 2 : ℝ) * (d / 2 + 1)) * Real.sin β ^ 2 * wignerSmallD d i k β := by
  by_cases hik : i ≤ d ∧ k ≤ d
  · set i' : Fin (d + 1) := ⟨i, by omega⟩
    set k' : Fin (d + 1) := ⟨k, by omega⟩
    have hD1 (μ : Fin (d + 1)) :
        (smallDMatrix d β * lieMatrixY d) i' μ = ((deriv (wignerSmallD d i μ) β : ℝ) : ℂ) := by
      rw [smallDMatrix_mul_lieMatrixY_apply, deriv_wignerSmallD]
    have hD2 : (smallDMatrix d β * lieMatrixY d * lieMatrixY d) i' k' =
        ((deriv (deriv (wignerSmallD d i k)) β : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      simp only [hD1]
      rw [sum_mul_lieMatrixY d (fun μ ↦ ((deriv (wignerSmallD d i μ) β : ℝ) : ℂ)),
        deriv_deriv_wignerSmallD]
      push_cast
      ring
    have h := congrFun (congrFun (smallDMatrix_ode d β) i') k'
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hD1, hD2,
      lieMatrixZ_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      smallDMatrix_apply] at h
    have h' : ((Real.sin β ^ 2 * deriv (deriv (wignerSmallD d i k)) β +
        Real.sin β * Real.cos β * deriv (wignerSmallD d i k) β -
        (magneticWeight d i ^ 2 + magneticWeight d k ^ 2 -
          2 * magneticWeight d i * magneticWeight d k * Real.cos β) * wignerSmallD d i k β : ℝ) :
            ℂ) =
        ((-((d / 2 : ℝ) * (d / 2 + 1)) * Real.sin β ^ 2 * wignerSmallD d i k β : ℝ) : ℂ) := by
      push_cast at h ⊢
      linear_combination h - ((magneticWeight d i : ℂ) ^ 2 + (magneticWeight d k : ℂ) ^ 2 -
        2 * magneticWeight d i * magneticWeight d k * Complex.cos β) * wignerSmallD d i k β * I_sq
    exact_mod_cast h'
  · have h0 : wignerSmallD d i k = fun _ ↦ 0 := funext fun t ↦ by
      rcases not_and_or.1 hik with hi | hk
      · exact wignerSmallD_eq_zero_of_lt_left (by omega) k t
      · exact wignerSmallD_eq_zero_of_lt_right (by omega) i t
    simp [h0]

/-- **The differential equation of `d^j_{m'm}`.** Wherever `sin β ≠ 0`,
`d'' + cot β d' - (m'² + m² - 2 m' m cos β) / sin² β · d = -j (j + 1) d`. -/
theorem wignerSmallD_ode (d i k : ℕ) {β : ℝ} (hβ : Real.sin β ≠ 0) :
    deriv (deriv (wignerSmallD d i k)) β + Real.cot β * deriv (wignerSmallD d i k) β -
        (magneticWeight d i ^ 2 + magneticWeight d k ^ 2 -
            2 * magneticWeight d i * magneticWeight d k * Real.cos β) /
          Real.sin β ^ 2 * wignerSmallD d i k β =
      -((d / 2 : ℝ) * (d / 2 + 1)) * wignerSmallD d i k β := by
  have h := sub_eq_zero.2 (wignerSmallD_ode_mul_sin_sq d i k β)
  rw [← sub_eq_zero, Real.cot_eq_cos_div_sin]
  convert congrArg (· / Real.sin β ^ 2) h using 1
  · field_simp
  · rw [zero_div]

end TauCeti.SU2
