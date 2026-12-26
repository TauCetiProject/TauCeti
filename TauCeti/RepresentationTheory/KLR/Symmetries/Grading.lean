/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Symmetries.Basic
public import TauCeti.RepresentationTheory.KLR.Grading

/-!
# Grading of diagram reflections of the quiver Hecke algebra

The horizontal reflection `ω` preserves the coloured word span `QuiverHeckeAlgebra.gradedPiece`
of each degree (`QuiverHeckeAlgebra.unop_reverseOpEquiv_mem_gradedPiece_iff`), for all
parameters: it reverses each word, and sends a coloured generator `g e(i)` to `e(i) g`, which is
again a coloured generator of the same degree. For homogeneous parameters `ω` is therefore a
graded anti-involution.

Strand reversal also preserves these spans. It reverses the positions of the dots
and exchanges the two colours at each crossing, whose degree is symmetric in them.

-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open MulOpposite

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

section Grading

/-- Horizontal reflection preserves the span of coloured words of each degree, for all
parameters. -/
theorem unop_reverseOpEquiv_mem_gradedPiece {d : ℤ} {a : QuiverHeckeAlgebra P n}
    (ha : a ∈ gradedPiece P n d) : unop (reverseOpEquiv P n a) ∈ gradedPiece P n d := by
  rw [gradedPiece_def] at ha
  -- `ω` reverses each word, and sends a coloured generator `g e(i)` to `e(i) g`, which is a
  -- coloured generator of the same degree.
  refine TauCeti.GradedAlgebra.unop_map_mem_of_mem_wordSpan (reverseOpEquiv P n)
    (AddMonoidHom.id ℤ) (fun s => ?_) ha
  obtain ⟨g, i⟩ := s
  cases g with
  | idempotent j =>
    simpa only [coloredGenerator_idempotent, map_mul, reverseOpEquiv_e, unop_mul, unop_op,
      generatorDegree_idempotent, AddMonoidHom.id_apply, zero_add] using
      SetLike.mul_mem_graded (e_mem_gradedPiece P i) (e_mem_gradedPiece P j)
  | dot r => simpa [(commute_y_e r i).eq] using y_mul_e_mem_gradedPiece P r i
  | crossing r =>
    have h := psi_mul_e_mem_gradedPiece P r (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    rw [A.crossingDegree_comm] at h
    simpa [e_mul_psi] using h

/-- Horizontal reflection preserves and reflects membership in each homogeneous piece. -/
@[simp]
theorem unop_reverseOpEquiv_mem_gradedPiece_iff {d : ℤ} {a : QuiverHeckeAlgebra P n} :
    unop (reverseOpEquiv P n a) ∈ gradedPiece P n d ↔ a ∈ gradedPiece P n d := by
  refine ⟨fun ha => ?_, unop_reverseOpEquiv_mem_gradedPiece⟩
  simpa using unop_reverseOpEquiv_mem_gradedPiece ha

/-- Reversing the strand order preserves the span of coloured words of each degree. -/
theorem strandRevEquiv_mem_gradedPiece {d : ℤ} {a : QuiverHeckeAlgebra P n}
    (ha : a ∈ gradedPiece P n d) : strandRevEquiv P n a ∈ gradedPiece P n d := by
  rw [gradedPiece_def] at ha
  refine TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (strandRevEquiv P n)
    (AddMonoidHom.id ℤ) (fun s => ?_) ha
  obtain ⟨g, i⟩ := s
  cases g with
  | idempotent j =>
    simpa only [coloredGenerator_idempotent, map_mul, strandRevEquiv_e,
      generatorDegree_idempotent, AddMonoidHom.id_apply, zero_add] using
      SetLike.mul_mem_graded (e_mem_gradedPiece P (j ∘ Fin.rev))
        (e_mem_gradedPiece P (i ∘ Fin.rev))
  | dot r => simpa using y_mul_e_mem_gradedPiece P r.rev (i ∘ Fin.rev)
  | crossing r =>
    have h := neg_mem (psi_mul_e_mem_gradedPiece P r.rev (i ∘ Fin.rev))
    simp only [BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc,
      BraidGroup.strand_rev, BraidGroup.strandSucc_rev, Function.comp_apply, Fin.rev_rev,
      ← neg_mul] at h
    rw [A.crossingDegree_comm] at h
    simpa only [coloredGenerator_crossing, map_mul, strandRevEquiv_psi, strandRevEquiv_e,
      AddMonoidHom.id_apply, generatorDegree_crossing, BraidGroup.mk_eq_strand,
      BraidGroup.mk_eq_strandSucc] using h

/-- Strand reversal preserves and reflects membership in each degree piece. -/
@[simp]
theorem strandRevEquiv_mem_gradedPiece_iff {d : ℤ} {a : QuiverHeckeAlgebra P n} :
    strandRevEquiv P n a ∈ gradedPiece P n d ↔ a ∈ gradedPiece P n d := by
  refine ⟨fun ha => ?_, strandRevEquiv_mem_gradedPiece⟩
  simpa using strandRevEquiv_mem_gradedPiece ha

end Grading

end TauCeti.KLR.QuiverHeckeAlgebra
