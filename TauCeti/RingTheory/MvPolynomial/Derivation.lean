/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# The polynomial derivation constructor equivalence

The linear equivalence `MvPolynomial.mkDerivationEquiv` sends generator values to
`MvPolynomial.mkDerivation`. Its inverse records the values of a derivation on
`MvPolynomial.X`. These application equations allow users to normalize either
map without unfolding the implementation of the equivalence.
-/

public section

namespace MvPolynomial

variable {σ R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [Module (MvPolynomial σ R) A] [IsScalarTower R (MvPolynomial σ R) A]

/-- The constructor equivalence sends generator values to the corresponding derivation. -/
@[simp]
theorem mkDerivationEquiv_apply (f : σ → A) :
    mkDerivationEquiv R f = mkDerivation R f :=
  (rfl)

/-- The inverse constructor equivalence records the values on polynomial variables. -/
@[simp]
theorem mkDerivationEquiv_symm_apply (D : Derivation R (MvPolynomial σ R) A) :
    (mkDerivationEquiv R).symm D = fun i => D (X i) :=
  (rfl)

end MvPolynomial
