/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Path length on truncated path algebras

A monomial ideal is spanned by the paths it contains, each homogeneous for the
integer path-length grading. This applies in particular to every power of the arrow ideal.
Over a commutative ring, `TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece`
therefore gives the integer path-length grading on every truncation, including
the quotient in which all products of two arrows vanish.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

universe u v w
attribute [local instance] integerGradedAlgebra

/-- Every power of the arrow ideal is homogeneous for the integer path-length grading. -/
theorem isHomogeneous_arrowIdeal_pow (k : Type w) (Q : Type u) [CommSemiring k]
    [Quiver.{v} Q] [Finite Q] (n : ℕ) :
    (arrowIdeal k Q ^ n).IsHomogeneous (integerGrade k Q) :=
  (isMonomialIdeal_arrowIdeal_pow k Q n).isHomogeneous_integerGrade

variable (k : Type w) (Q : Type u) [CommRing k] [Quiver.{v} Q] [Finite Q]

/-- The images of the integer path-length pieces modulo the `n`th power of the arrow ideal. -/
abbrev arrowIdealQuotientPiece (n : ℕ) :=
  TauCeti.GradedAlgebra.quotientPiece (integerGrade k Q) (arrowIdeal k Q ^ n)

instance (n : ℕ) : GradedAlgebra (arrowIdealQuotientPiece k Q n) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ (isHomogeneous_arrowIdeal_pow k Q n)

/-- The internal path-length grading on the truncated path algebra. -/
abbrev arrowIdealQuotientGrading (n : ℕ) :=
  InternalGrading.ofDecomposition (arrowIdealQuotientPiece k Q n)

end TauCeti.PathAlgebra
