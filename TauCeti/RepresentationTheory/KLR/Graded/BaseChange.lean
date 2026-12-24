/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BaseChange
public import TauCeti.RepresentationTheory.KLR.Grading
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of quiver Hecke word-degree pieces

Coefficient extension identifies the scalar extension of each span of coloured words of a
given degree with the corresponding span over the new coefficient ring. This holds for
all parameter families, and hence applies to homogeneous gradings and their cyclotomic
quotients. The word-span argument follows the degreewise base change for Serre presentations
in `TauCeti.QuantumGroups.HalfAlgebra.Serre.BaseChange`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  [Algebra k k'] {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'}
  {n : ℕ} (hP : P.map (algebraMap k k') = P')

private theorem baseChangeAlgEquiv_word (l : List (Generator I n × (Fin n → I))) :
    baseChangeAlgEquiv hP (1 ⊗ₜ[k] (l.map (coloredGenerator P)).prod) =
      (l.map (coloredGenerator P')).prod := by
  have hgen (s : Generator I n × (Fin n → I)) :
      map (algebraMap k k') hP (coloredGenerator P s) = coloredGenerator P' s := by
    obtain ⟨g, i⟩ := s
    cases g <;> simp only [coloredGenerator_idempotent, coloredGenerator_dot,
      coloredGenerator_crossing, map_mul, map_e, map_y, map_psi]
  rw [baseChangeAlgEquiv_tmul, one_smul, map_list_prod, List.map_map]
  simp only [Function.comp_def, hgen]

/-- Scalar extension carries each coloured word-degree span onto the corresponding span. -/
theorem map_baseChange_gradedPiece (d : ℤ) :
    ((gradedPiece P n d).baseChange k').map (baseChangeAlgEquiv hP).toLinearMap =
      gradedPiece P' n d := by
  simp only [gradedPiece_def, TauCeti.GradedAlgebra.wordSpan_def, Submodule.baseChange_span,
    Submodule.map_span, Set.image_image]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, (baseChangeAlgEquiv_word hP l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, baseChangeAlgEquiv_word hP l⟩

end TauCeti.KLR.QuiverHeckeAlgebra
