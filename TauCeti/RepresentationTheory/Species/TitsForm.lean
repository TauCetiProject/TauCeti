/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.RepresentationTheory.Species.Field
import TauCeti.LinearAlgebra.QuadraticForm.Matrix

/-!
# The Euler and Tits forms of a field species

The Euler form weights each vertex by the dimension of its division algebra and
each ordered pair by the dimension of its arrow space, all over the common field.
Evaluating on the diagonal gives the Tits form. Its full polarization has matrix
`diag(d) C`, where `C` is the Cartan matrix and `d` is the vector of vertex weights.

As in `TauCeti.RepresentationTheory.Quiver.EulerForm`, the forms use the source in
the first argument and the target in the second. The integral coefficients can be
read in any commutative ring, including the reals for the positivity criterion.
The polarization formula also holds in characteristic two.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*, Definition 7.7
(arXiv:1109.2107v1, Definition 6.7).
-/

public noncomputable section

open Module Matrix

namespace TauCeti.FieldSpecies

variable {k ι R : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CommRing R]
  (S : FieldSpecies k ι)

/-- The Euler form with ground-field dimensions as coefficients. -/
def eulerForm : LinearMap.BilinForm R (ι → R) :=
  Matrix.toBilin' (diagonal (fun i ↦ (finrank k (S.D i) : R)) -
    Matrix.of fun i j ↦ (finrank k (S.M i j) : R))

/-- The Euler matrix subtracts the arrow dimensions from the diagonal of vertex weights. -/
@[simp]
theorem toMatrix'_eulerForm :
    LinearMap.BilinForm.toMatrix' (S.eulerForm (R := R)) =
      diagonal (fun i ↦ (finrank k (S.D i) : R)) -
        Matrix.of fun i j ↦ (finrank k (S.M i j) : R) := by
  rw [eulerForm, LinearMap.BilinForm.toMatrix'_toBilin']

/-- The arrow term pairs the source of the first vector with the target of the second. -/
theorem eulerForm_apply (x y : ι → R) :
    S.eulerForm x y = (∑ i, (finrank k (S.D i) : R) * x i * y i) -
      ∑ i, ∑ j, (finrank k (S.M i j) : R) * x i * y j := by
  simp [eulerForm, Matrix.toBilin'_apply, diagonal_apply, mul_ite,
    mul_comm, mul_left_comm]

/-- The Tits quadratic form, obtained by evaluating the Euler form on the diagonal. -/
def titsForm : QuadraticForm R (ι → R) :=
  S.eulerForm.toQuadraticMap

/-- The Tits form is the quadratic map associated to the Euler form. -/
theorem titsForm_eq : S.titsForm (R := R) = S.eulerForm.toQuadraticMap := (rfl)

/-- Evaluating the Tits form amounts to using the same vector in both Euler arguments. -/
@[simp]
theorem titsForm_apply_eq_eulerForm (x : ι → R) : S.titsForm x = S.eulerForm x x := by
  rw [titsForm_eq, LinearMap.BilinMap.toQuadraticMap_apply]

/-- The vertex and arrow contributions to the Tits form. -/
theorem titsForm_apply (x : ι → R) :
    S.titsForm x = (∑ i, (finrank k (S.D i) : R) * x i ^ 2) -
      ∑ i, ∑ j, (finrank k (S.M i j) : R) * x i * x j := by
  simp only [titsForm_apply_eq_eulerForm, eulerForm_apply, sq, mul_assoc]

/-- The full polar form is the sum of the Euler form and its transpose. -/
theorem polarBilin_titsForm :
    (S.titsForm (R := R)).polarBilin = S.eulerForm + LinearMap.flip S.eulerForm := by
  rw [titsForm_eq, LinearMap.BilinMap.polarBilin_toQuadraticMap]

/-- The matrix of the full polarization, in the vertex basis, is the Cartan matrix
weighted by the ground-field dimensions of the division algebras. -/
theorem toMatrix'_polarBilin_titsForm :
    LinearMap.BilinForm.toMatrix' (S.titsForm (R := R)).polarBilin =
      diagonal (fun i ↦ (finrank k (S.D i) : R)) * S.cartanMatrix.map (Int.cast : ℤ → R) := by
  have hE := Matrix.toMatrix_polarBilin_toQuadraticForm'
    (LinearMap.BilinForm.toMatrix' (S.eulerForm (R := R)))
  rw [LinearMap.BilinForm.toMatrix_basisFun, toMatrix'_eulerForm] at hE
  -- `Matrix.toQuadraticForm'` takes the diagonal of `Matrix.toBilin'` by definition.
  refine hE.trans ?_
  rw [transpose_sub, diagonal_transpose, sub_add_sub_comm, diagonal_add]
  ext i j
  have h := congrArg (Int.cast : ℤ → R) (S.finrank_mul_cartanMatrix_apply i j)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, apply_ite (Int.cast : ℤ → R),
    Int.cast_ofNat, Int.cast_zero, Int.cast_add, Nat.cast_add] at h
  rw [diagonal_mul, Matrix.map_apply, h]
  simp only [Matrix.sub_apply, diagonal_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.of_apply, two_mul]

/-- Twice the Tits form is the quadratic expression of the weighted Cartan matrix.
Over the reals this gives the normalization by one half. -/
theorem two_mul_titsForm (x : ι → R) :
    2 * S.titsForm x = x ⬝ᵥ (diagonal (fun i ↦ (finrank k (S.D i) : R)) *
      S.cartanMatrix.map (Int.cast : ℤ → R)) *ᵥ x := by
  rw [← toMatrix'_polarBilin_titsForm, ← QuadraticMap.polar_eq_dotProduct_toMatrix'_mulVec,
    QuadraticMap.polar_self, two_smul, two_mul]

end TauCeti.FieldSpecies
