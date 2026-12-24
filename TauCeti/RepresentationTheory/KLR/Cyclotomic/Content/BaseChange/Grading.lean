/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.BaseChange.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange.Grading
import Mathlib.LinearAlgebra.TensorProduct.Decomposition

/-!
# Scalar extension of graded cyclotomic blocks

The fixed-content scalar-extension equivalence preserves the spans of each word degree,
by compatibility of scalar extension with compression by the content idempotent. For
homogeneous parameters this gives a linear equivalence in each degree, including for
nonflat coefficient specializations. This is the degreewise comparison needed to pass
from the universal homogeneous cyclotomic family to its fibres.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  [Algebra k k'] {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'}
  {n : ℕ} {Λ : I → ℕ} (hP : P.map (algebraMap k k') = P')

/-- Scalar extension carries each fixed-content word-degree span onto the corresponding span. -/
theorem map_baseChange_contentGradedPiece (ν : I →₀ ℕ) (d : ℤ) :
    ((contentGradedPiece P Λ (n := n) ν d).baseChange k').map
      (contentBaseChangeAlgEquiv hP ν).toLinearMap = contentGradedPiece P' Λ ν d := by
  let e := isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν
  let e' := isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν
  have hcomp :
      (contentBaseChangeAlgEquiv hP ν).toLinearMap.comp (e.compressLinearMap.baseChange k') =
        e'.compressLinearMap.comp (baseChangeAlgEquiv hP).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul a x => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [contentGradedPiece_def, ← e.map_compressLinearMap_grading _
    (mkAlgHom_contentIdempotent_mem_gradedPiece P Λ ν), Submodule.baseChange_map,
    ← Submodule.map_comp, hcomp, Submodule.map_comp, map_baseChange_gradedPiece,
    e'.map_compressLinearMap_grading _ (mkAlgHom_contentIdempotent_mem_gradedPiece P' Λ ν),
    contentGradedPiece_def]

variable [Fact P.IsHomogeneous]

/-- Scalar extension commutes with each homogeneous piece of a fixed-content cyclotomic
quotient. -/
def contentGradedPieceBaseChangeEquiv (ν : I →₀ ℕ) (d : ℤ) :
    k' ⊗[k] contentGradedPiece P Λ (n := n) ν d ≃ₗ[k'] contentGradedPiece P' Λ (n := n) ν d :=
  (LinearEquiv.ofBijective ((contentGradedPiece P Λ ν d).toBaseChange k')
    (DirectSum.toBaseChange_bijective (contentGradedPiece P Λ ν) d)).trans
    ((contentBaseChangeAlgEquiv hP ν).toLinearEquiv.ofSubmodules _ _
      (map_baseChange_contentGradedPiece hP ν d))

/-- The comparison in each degree is induced by the cyclotomic algebra comparison. -/
@[simp]
theorem coe_contentGradedPieceBaseChangeEquiv_tmul (ν : I →₀ ℕ) (d : ℤ) (a : k')
    (x : contentGradedPiece P Λ (n := n) ν d) :
    (contentGradedPieceBaseChangeEquiv hP ν d (a ⊗ₜ[k] x) :
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner) =
        contentBaseChangeAlgEquiv hP ν (a ⊗ₜ[k] (x : _)) := by
  simp only [contentGradedPieceBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, LinearEquiv.ofSubmodules_apply,
    Submodule.coe_toBaseChange_tmul, AlgEquiv.toLinearEquiv_apply]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
