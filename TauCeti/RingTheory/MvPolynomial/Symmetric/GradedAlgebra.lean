/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Constant-weight gradings on symmetric polynomials

Giving every variable the same weight preserves symmetry under homogeneous projection.
Consequently the symmetric subalgebra inherits the ambient weighted polynomial grading.
This includes ordinary polynomial degree and the integer grading in which variables have
degree two, used for nilHecke algebras. The instance restricts the ambient grading
using `Subalgebra.gradedAlgebra` and `MvPolynomial.IsSymmetric.weightedHomogeneousComponent`.
-/

public section

namespace TauCeti

open MvPolynomial

variable {σ R M : Type*} [CommSemiring R] [AddCommMonoid M] [DecidableEq M]

/-- Symmetric polynomials are closed under homogeneous projection when the variables
have a common weight. -/
theorem symmetricSubalgebra_isHomogeneous (c : M) :
    let := weightedGradedAlgebra R (fun _ : σ => c)
    DirectSum.SetLike.IsHomogeneous (weightedHomogeneousSubmodule R (fun _ : σ => c))
      (symmetricSubalgebra σ R) := by
  let := weightedGradedAlgebra R (fun _ : σ => c)
  dsimp only
  intro d p hp
  apply (mem_symmetricSubalgebra _).mpr
  simpa only [coe_decompose_weightedHomogeneousSubmodule] using
    ((mem_symmetricSubalgebra p).mp hp).weightedHomogeneousComponent c d

/-- The symmetric subalgebra is graded by any common weight on the variables. -/
noncomputable instance symmetricSubalgebraGradedAlgebra (c : M) :
    GradedAlgebra ((symmetricSubalgebra σ R).grading
      (weightedHomogeneousSubmodule R (fun _ : σ => c))) := by
  letI := weightedGradedAlgebra R (fun _ : σ => c)
  exact Subalgebra.gradedAlgebra (symmetricSubalgebra_isHomogeneous c)

end TauCeti
