/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Basic

/-!
# The Laurent grading is outside the domain of right Koszulity

The monomial of exponent `-1` is a nonzero element of a negative homogeneous piece.
-/

public section

namespace TauCeti

/-- The exponent grading of the Laurent polynomial ring is not right Koszul. -/
theorem not_isRightKoszul_laurentGrading (k : Type*) [CommRing k] [Nontrivial k] :
    let G : InternalGrading k (AddMonoidAlgebra k ℤ) ℤ :=
      ⟨AddMonoidAlgebra.grade k, AddMonoidAlgebra.grade.isInternal⟩
    letI : GradedAlgebra G.piece := AddMonoidAlgebra.grade.gradedAlgebra
    ¬ G.IsRightKoszul := by
  dsimp only
  intro hk
  have hz := (Submodule.eq_bot_iff _).1 (hk.piece_eq_bot_of_neg (-1) (by decide)) _
    (AddMonoidAlgebra.single_mem_grade (-1 : ℤ) (1 : k))
  exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero hz

end TauCeti
