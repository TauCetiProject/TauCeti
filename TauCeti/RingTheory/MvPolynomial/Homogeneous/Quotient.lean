/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Coordinates in the quotient of a polynomial ring by a homogeneous ideal

Let `I` be a homogeneous ideal of `R[X]`, `X = (Xⱼ)_{j ∈ σ}`, graded by total degree, and give
`R[X] ⧸ I` the induced grading `HomogeneousIdeal.quotientGrading`. The class of each coordinate
`Xⱼ` has degree one (`HomogeneousIdeal.mk_X_mem_quotientGrading`), for any set of coordinates `σ`.
-/

public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HomogeneousIdeal

/-- The class of each coordinate `Xⱼ` has degree one, for any set of coordinates. -/
theorem mk_X_mem_quotientGrading {σ R : Type*} [CommRing R]
    (I : HomogeneousIdeal (homogeneousSubmodule σ R)) (j : σ) :
    Ideal.Quotient.mk I.toIdeal (X j) ∈ I.quotientGrading 1 :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_X R j)

end HomogeneousIdeal
