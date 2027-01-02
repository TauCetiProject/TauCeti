/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.RepresentationTheory.ConjugateSelfDual
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Invariant
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Inverse
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose

/-!
# Conjugate-dual forms of matrix representations

Let `χ : L → {±1}` be a homomorphism and `ρ` a homomorphism from its kernel to `GL_n(A)`. This file
states in terms of matrices when the bilinear form `uᵀ C⁻¹ v`, for `C ∈ GL_n(A)`, is conjugate-dual
for the representation `Representation.ofGL ρ`, in the sense of
`Representation.IsConjugateDualForm`.

## Main results

* `Representation.isConjugateDualForm_toBilin'_inv_iff`: the conditions on a conjugate-dual form in
  terms of matrices.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace Representation

variable {A L n : Type*} [CommRing A] [Group L] [Fintype n] [DecidableEq n] {χ : L →* ℤˣ} {s : L}
  {b : ℤˣ}

/-- **Conjugate-dual forms in matrices.** The form `uᵀ C⁻¹ v` is conjugate-dual of sign `b` for a
homomorphism `ρ` to `GL_n(A)` if and only if `ρ(s g s⁻¹) C = C (ρ(g)⁻¹)ᵀ` for all `g` and
`C (C⁻¹)ᵀ = b ρ(s²)`. -/
theorem isConjugateDualForm_toBilin'_inv_iff {ρ : χ.ker →* GL n A} {C : GL n A} :
    (ofGL ρ).IsConjugateDualForm s b (Matrix.toBilin' (↑C⁻¹ : Matrix n n A)) ↔
      (∀ g, ρ (MulAut.conjNormal s g) * C = C * inverseTranspose (ρ g)) ∧
        (↑(C * inverseTranspose C) : Matrix n n A) = b • (ρ (χ.kerMulSelf s) : Matrix n n A) := by
  have hnd : (Matrix.toBilin' (↑C⁻¹ : Matrix n n A)).Nondegenerate := by
    simpa only [Matrix.coe_units_inv] using Matrix.nondegenerate_toBilin'_inv C.isUnit
  rw [isConjugateDualForm_iff, and_iff_right hnd]
  refine and_congr (forall_congr' fun g ↦ ?_) ?_
  · have h₁ := LinearMap.BilinForm.transpose_mul_toMatrix'_mul_eq_smul_iff
      (Matrix.toBilin' (↑C⁻¹ : Matrix n n A)) (ρ g) (ρ (MulAut.conjNormal s g)) 1
    have h₂ := transpose_mul_mul_eq_smul_iff (ρ g) C⁻¹ (ρ (MulAut.conjNormal s g)) 1
    rw [LinearMap.BilinForm.toMatrix'_toBilin', h₂] at h₁
    simpa [← Units.val_inj] using h₁.symm
  · have h (u v : n → A) : (Matrix.toBilin' (↑C⁻¹ : Matrix n n A) v u =
          b • Matrix.toBilin' (↑C⁻¹ : Matrix n n A) u (ofGL ρ (χ.kerMulSelf s) v)) ↔
        Matrix.toBilin' (↑(inverseTranspose C) : Matrix n n A) u v =
          Matrix.toBilin' (b • (↑(C⁻¹ * ρ (χ.kerMulSelf s)) : Matrix n n A)) u v := by
      refine Eq.congr ?_ ?_
      · rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', coe_inverseTranspose,
          Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      · rcases Int.units_eq_one_or b with rfl | rfl <;>
          simp [Matrix.toBilin'_apply', Matrix.mulVec_mulVec]
    simp only [h]
    rw [← LinearMap.ext_iff₂, Matrix.toBilin'.injective.eq_iff]
    rw [Units.val_mul, Units.val_mul, ← C.isUnit.mul_right_inj (b := (inverseTranspose C).val),
      mul_smul_comm, Units.mul_inv_cancel_left]

end Representation
