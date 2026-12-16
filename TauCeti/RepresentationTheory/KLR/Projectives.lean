/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal

/-!
# Graded sequence projectives

The left ideal `Rₙ e(i)` of a sequence idempotent inherits the algebra grading and is
projective in the graded module category.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
variable {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ} [Fact P.IsHomogeneous]

/-! ### Sequence projectives -/

section SequenceIdeal

open CategoryTheory

variable (n) in
/-- The left ideal `Rₙ e(𝐢)` of a colour sequence `𝐢`, with the inherited grading: the graded
projective module `P(𝐢)`. -/
abbrev sequenceIdealModule (i : Fin n → I) : GradedModuleCat (gradedPiece P n) :=
  GradedModuleCat.ofIdeal (gradedPiece P n) (Ideal.span {e i})
    (Ideal.isHomogeneous_span_singleton _ ⟨0, e_mem_gradedPiece P i⟩)

/-- The sequence ideal `Rₙ e(𝐢)` is a projective object in the graded module category. -/
instance (i : Fin n → I) : Projective (sequenceIdealModule P n i) :=
  GradedModuleCat.projective_ofIdeal_span_singleton (isIdempotentElem_e P n i) _

end SequenceIdeal

end TauCeti.KLR.QuiverHeckeAlgebra
