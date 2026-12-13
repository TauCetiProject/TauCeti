/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Symmetries.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.RepresentationTheory.KLR.Symmetries.Grading

/-!
# Grading of the cyclotomic anti-involution

The anti-involution `ω` preserves the coloured word spans of each degree
(`QuiverHeckeAlgebra.unop_reverseOpEquiv_mem_gradedPiece_iff`), so the descended
anti-involution preserves the homogeneous pieces of the cyclotomic quotient
(`CyclotomicQuiverHeckeAlgebra.unop_reverseOpEquiv_mem_gradedPiece_iff`).
For homogeneous parameters this makes it a graded anti-involution.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open MulOpposite QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

/-- The cyclotomic anti-involution preserves the homogeneous piece of each degree, for all
parameters. -/
theorem unop_reverseOpEquiv_mem_gradedPiece {d : ℤ} {x : CyclotomicQuiverHeckeAlgebra P n Λ}
    (hx : x ∈ gradedPiece P n Λ d) : unop (reverseOpEquiv P n Λ x) ∈ gradedPiece P n Λ d := by
  obtain ⟨a, ha, rfl⟩ := mem_gradedPiece_iff.mp hx
  simpa only [reverseOpEquiv_mkAlgHom, unop_op] using mkAlgHom_mem_gradedPiece (Λ := Λ)
    (QuiverHeckeAlgebra.unop_reverseOpEquiv_mem_gradedPiece ha)

/-- The cyclotomic anti-involution preserves and reflects membership in each homogeneous
piece. It is not a simp lemma: `mem_gradedPiece_iff` already unfolds both sides to quiver Hecke
representatives. -/
theorem unop_reverseOpEquiv_mem_gradedPiece_iff {d : ℤ}
    {x : CyclotomicQuiverHeckeAlgebra P n Λ} :
    unop (reverseOpEquiv P n Λ x) ∈ gradedPiece P n Λ d ↔ x ∈ gradedPiece P n Λ d := by
  refine ⟨fun hx => ?_, unop_reverseOpEquiv_mem_gradedPiece⟩
  simpa only [reverseOpEquiv_unop_reverseOpEquiv, unop_op] using
    unop_reverseOpEquiv_mem_gradedPiece hx

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
