/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Linear substitution by a block extension

Extending a matrix by a final identity block of size one fixes the last variable and
acts on polynomials in the earlier variables by the original substitution. These rules
let one restrict polynomial actions along the block embedding.
-/

public section

namespace MvPolynomial

variable {R : Type*} [CommSemiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)

/-- Substitution by the extended matrix fixes the last variable. -/
@[simp high]
theorem linearSubst_blockSucc_X_last :
    linearSubst M.blockSucc (X (Fin.last n)) = X (Fin.last n) := by
  simp [linearSubst_X, Fin.sum_univ_castSucc, Matrix.blockSucc_last_castSucc,
    Matrix.blockSucc_last_last]

/-- Substitution by the extended matrix commutes with adjoining a final variable. -/
@[simp]
theorem linearSubst_blockSucc_rename_castSucc (p : MvPolynomial (Fin n) R) :
    linearSubst M.blockSucc (rename Fin.castSucc p) =
      rename Fin.castSucc (linearSubst M p) := by
  have h : (linearSubst M.blockSucc).comp (rename Fin.castSucc) =
      (rename Fin.castSucc).comp (linearSubst M) := by
    ext i
    simp [linearSubst_X, Fin.sum_univ_castSucc, Matrix.blockSucc_castSucc_castSucc,
      Matrix.blockSucc_castSucc_last]
  exact DFunLike.congr_fun h p

end MvPolynomial
