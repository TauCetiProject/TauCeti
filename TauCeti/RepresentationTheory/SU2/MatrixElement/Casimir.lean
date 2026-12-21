/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.MatrixElement.Infinitesimal

/-!
# The two Casimir operators on SU(2)

Right multiplication differentiates a row of the matrix elements of spin `j = d / 2` by
multiplying it on the right by the infinitesimal matrix. Left multiplication acts on columns
instead. In particular the two torus fields read off the column and row weights respectively.

`TauCeti.SU2.rightCasimir_matrixElement` and `TauCeti.SU2.leftCasimir_matrixElement` give
the common eigenvalue `-j (j + 1)` on the whole group, including the singular Euler angles.
The normalization uses the half-angle torus so that the three squares sum to the scalar
matrix of `TauCeti.SU2.casimir_lieMatrix`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.10.3, pp. 370–372.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (8.4.12), p. 297.
-/

public section

open Matrix Complex

namespace TauCeti.SU2

noncomputable section

/-- Differentiate along `g * Y t` at `t = 0`. For a curve through the identity this gives
the derivative at `g` along right multiplication. -/
def rightField (Y : ℝ → SU2) (f : SU2 → ℂ) (g : SU2) : ℂ :=
  deriv (fun t ↦ f (g * Y t)) 0

/-- Differentiate along `Y t * g` at `t = 0`. For a curve through the identity this gives
the derivative at `g` along left multiplication. -/
def leftField (Y : ℝ → SU2) (f : SU2 → ℂ) (g : SU2) : ℂ :=
  deriv (fun t ↦ f (Y t * g)) 0

theorem rightField_apply (Y : ℝ → SU2) (f : SU2 → ℂ) (g : SU2) :
    rightField Y f g = deriv (fun t ↦ f (g * Y t)) 0 := (rfl)

theorem leftField_apply (Y : ℝ → SU2) (f : SU2 → ℂ) (g : SU2) :
    leftField Y f g = deriv (fun t ↦ f (Y t * g)) 0 := (rfl)

@[simp]
theorem rightField_const (Y : ℝ → SU2) (c : ℂ) (g : SU2) :
    rightField Y (fun _ ↦ c) g = 0 := by
  rw [rightField_apply, deriv_const]

@[simp]
theorem leftField_const (Y : ℝ → SU2) (c : ℂ) (g : SU2) :
    leftField Y (fun _ ↦ c) g = 0 := by
  rw [leftField_apply, deriv_const]

/-- The Casimir for right multiplication, the sum of squares along the three spin axes. -/
def rightCasimir (f : SU2 → ℂ) (g : SU2) : ℂ :=
  rightField eulerMiddleX (rightField eulerMiddleX f) g +
    rightField eulerMiddle (rightField eulerMiddle f) g +
    rightField (fun t ↦ torusExp (t / 2)) (rightField (fun t ↦ torusExp (t / 2)) f) g

/-- The Casimir for left multiplication, with the same half-angle convention. -/
def leftCasimir (f : SU2 → ℂ) (g : SU2) : ℂ :=
  leftField eulerMiddleX (leftField eulerMiddleX f) g +
    leftField eulerMiddle (leftField eulerMiddle f) g +
    leftField (fun t ↦ torusExp (t / 2)) (leftField (fun t ↦ torusExp (t / 2)) f) g

theorem rightCasimir_apply (f : SU2 → ℂ) (g : SU2) :
    rightCasimir f g =
      rightField eulerMiddleX (rightField eulerMiddleX f) g +
      rightField eulerMiddle (rightField eulerMiddle f) g +
      rightField (fun t ↦ torusExp (t / 2)) (rightField (fun t ↦ torusExp (t / 2)) f) g := (rfl)

theorem leftCasimir_apply (f : SU2 → ℂ) (g : SU2) :
    leftCasimir f g =
      leftField eulerMiddleX (leftField eulerMiddleX f) g +
      leftField eulerMiddle (leftField eulerMiddle f) g +
      leftField (fun t ↦ torusExp (t / 2)) (leftField (fun t ↦ torusExp (t / 2)) f) g := (rfl)

@[simp]
theorem rightCasimir_const (c : ℂ) (g : SU2) : rightCasimir (fun _ ↦ c) g = 0 := by
  simp [rightCasimir_apply, rightField_apply]

@[simp]
theorem leftCasimir_const (c : ℂ) (g : SU2) : leftCasimir (fun _ ↦ c) g = 0 := by
  simp [leftCasimir_apply, leftField_apply]

variable (d : ℕ) {Y : ℝ → SU2} {L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}

/-- Differentiating the group law with the curve in the first factor gives `L D(g)`. -/
theorem hasDerivAt_matrixElement_mul_left_of_hasDerivAt {x : ℝ}
    (h : ∀ i k, HasDerivAt (fun t ↦ matrixElement d i k (Y t)) (L i k) x)
    (i k : Fin (d + 1)) (g : SU2) :
    HasDerivAt (fun t ↦ matrixElement d i k (Y t * g))
      (∑ μ, L i μ * matrixElement d μ k g) x := by
  simp only [matrixElement_mul]
  exact HasDerivAt.fun_sum fun μ _ ↦ (h i μ).mul_const _

/-- A right field acts on each row of matrix elements by right multiplication by `L`. -/
theorem rightField_matrixElement
    (h : ∀ i k, HasDerivAt (fun t ↦ matrixElement d i k (Y t)) (L i k) 0)
    (i k : Fin (d + 1)) (g : SU2) :
    rightField Y (matrixElement d i k) g = ((fun μ ↦ matrixElement d i μ g) ᵥ* L) k := by
  rw [rightField_apply, vecMul, dotProduct]
  exact (hasDerivAt_matrixElement_mul_of_hasDerivAt d h i k g).deriv

/-- A left field acts on each column of matrix elements by left multiplication by `L`. -/
theorem leftField_matrixElement
    (h : ∀ i k, HasDerivAt (fun t ↦ matrixElement d i k (Y t)) (L i k) 0)
    (i k : Fin (d + 1)) (g : SU2) :
    leftField Y (matrixElement d i k) g = (L *ᵥ (fun μ ↦ matrixElement d μ k g)) i := by
  rw [leftField_apply, mulVec, dotProduct]
  exact (hasDerivAt_matrixElement_mul_left_of_hasDerivAt d h i k g).deriv

/-- The right torus field reads the magnetic weight of the column. -/
@[simp]
theorem rightField_torusExp_matrixElement (i k : Fin (d + 1)) (g : SU2) :
    rightField (fun t ↦ torusExp (t / 2)) (matrixElement d i k) g =
      I * magneticWeight d k * matrixElement d i k g := by
  rw [rightField_matrixElement d (hasDerivAt_matrixElement_torusExp d), lieMatrixZ_def,
    vecMul_diagonal, mul_comm]

/-- The left torus field reads the magnetic weight of the row. -/
@[simp]
theorem leftField_torusExp_matrixElement (i k : Fin (d + 1)) (g : SU2) :
    leftField (fun t ↦ torusExp (t / 2)) (matrixElement d i k) g =
      I * magneticWeight d i * matrixElement d i k g := by
  rw [leftField_matrixElement d (hasDerivAt_matrixElement_torusExp d), lieMatrixZ_def,
    mulVec_diagonal]

private theorem rightField_rightField_matrixElement
    (h : ∀ i k, HasDerivAt (fun t ↦ matrixElement d i k (Y t)) (L i k) 0)
    (i k : Fin (d + 1)) (g : SU2) :
    rightField Y (rightField Y (matrixElement d i k)) g =
      ((fun μ ↦ matrixElement d i μ g) ᵥ* (L * L)) k := by
  rw [rightField_apply, ← vecMul_vecMul]
  simp only [rightField_matrixElement d h, vecMul, dotProduct]
  exact (HasDerivAt.fun_sum fun μ _ ↦
    (hasDerivAt_matrixElement_mul_of_hasDerivAt d h i μ g).mul_const (L μ k)).deriv

private theorem leftField_leftField_matrixElement
    (h : ∀ i k, HasDerivAt (fun t ↦ matrixElement d i k (Y t)) (L i k) 0)
    (i k : Fin (d + 1)) (g : SU2) :
    leftField Y (leftField Y (matrixElement d i k)) g =
      ((L * L) *ᵥ (fun μ ↦ matrixElement d μ k g)) i := by
  rw [leftField_apply, ← mulVec_mulVec]
  simp only [leftField_matrixElement d h, mulVec, dotProduct]
  exact (HasDerivAt.fun_sum fun μ _ ↦
    (hasDerivAt_matrixElement_mul_left_of_hasDerivAt d h μ k g).const_mul (L i μ)).deriv

/-- Every matrix element of spin `j = d / 2` has right Casimir eigenvalue `-j (j + 1)`. -/
@[simp]
theorem rightCasimir_matrixElement (i k : Fin (d + 1)) (g : SU2) :
    rightCasimir (matrixElement d i k) g =
      -((d / 2 : ℂ) * (d / 2 + 1)) * matrixElement d i k g := by
  rw [rightCasimir_apply,
    rightField_rightField_matrixElement d (hasDerivAt_matrixElement_eulerMiddleX d),
    rightField_rightField_matrixElement d (hasDerivAt_matrixElement_eulerMiddle d),
    rightField_rightField_matrixElement d (hasDerivAt_matrixElement_torusExp d)]
  simpa only [vecMul_add, vecMul_smul, vecMul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    using congrArg (fun M ↦ ((fun μ ↦ matrixElement d i μ g) ᵥ* M) k) (casimir_lieMatrix d)

/-- Every matrix element of spin `j = d / 2` has left Casimir eigenvalue `-j (j + 1)`. -/
@[simp]
theorem leftCasimir_matrixElement (i k : Fin (d + 1)) (g : SU2) :
    leftCasimir (matrixElement d i k) g =
      -((d / 2 : ℂ) * (d / 2 + 1)) * matrixElement d i k g := by
  rw [leftCasimir_apply,
    leftField_leftField_matrixElement d (hasDerivAt_matrixElement_eulerMiddleX d),
    leftField_leftField_matrixElement d (hasDerivAt_matrixElement_eulerMiddle d),
    leftField_leftField_matrixElement d (hasDerivAt_matrixElement_torusExp d)]
  simpa only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    using congrArg (fun M ↦ (M *ᵥ (fun μ ↦ matrixElement d μ k g)) i) (casimir_lieMatrix d)

end

end TauCeti.SU2
