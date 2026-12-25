/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BaseChange
public import TauCeti.RepresentationTheory.KLR.Grading
import TauCeti.RepresentationTheory.KLR.CoefficientGrading
import TauCeti.RingTheory.GradedAlgebra.Generators.BaseChange

/-!
# Scalar extension of quiver Hecke word-degree pieces

Coefficient extension identifies the scalar extension of each span of coloured words of a
given degree with the corresponding span over the new coefficient ring. This holds for
all parameter families, and hence applies to homogeneous gradings and their cyclotomic
quotients. The proof uses `TauCeti.GradedAlgebra.baseChange_wordSpan`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  [Algebra k k'] {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'}
  {n : ℕ} (hP : P.map (algebraMap k k') = P')

/-- Scalar extension carries each coloured word-degree span onto the corresponding span. -/
theorem map_baseChange_gradedPiece (d : ℤ) :
    ((gradedPiece P n d).baseChange k').map (baseChangeAlgEquiv hP).toLinearMap =
      gradedPiece P' n d := by
  simp only [gradedPiece_def, TauCeti.GradedAlgebra.baseChange_wordSpan,
    ← AlgEquiv.toAlgHom_toLinearMap, AlgHom.map_wordSpan, Function.comp_def,
    AlgEquiv.toAlgHom_apply, baseChangeAlgEquiv_tmul, one_smul, map_coloredGenerator]

end TauCeti.KLR.QuiverHeckeAlgebra
