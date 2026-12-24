/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
import TauCeti.RepresentationTheory.KLR.Graded.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Scalar extension of cyclotomic word-degree pieces

The scalar-extension equivalence sends the scalar extension of each cyclotomic word-degree
piece onto its counterpart. The statement uses the spans of coloured words in the quotient
and applies to all parameters. For homogeneous parameters it says that cyclotomic base
change preserves the grading.

The cyclotomic relations are those of Kang–Kashiwara, *Categorification of highest weight
modules via Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  [Algebra k k'] {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'}
  {n : ℕ} {Λ : I → ℕ} (hP : P.map (algebraMap k k') = P')

/-- Scalar extension carries each cyclotomic word-degree span onto the corresponding span. -/
theorem map_baseChange_gradedPiece (d : ℤ) :
    ((gradedPiece P n Λ d).baseChange k').map (baseChangeAlgEquiv hP).toLinearMap =
      gradedPiece P' n Λ d := by
  have hcomp :
      (baseChangeAlgEquiv (Λ := Λ) hP).toLinearMap.comp
        ((mkAlgHom (P := P) (n := n) (Λ := Λ)).toLinearMap.baseChange k') =
      (mkAlgHom (Λ := Λ)).toLinearMap.comp
        (QuiverHeckeAlgebra.baseChangeAlgEquiv hP).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul a x => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [gradedPiece_def, Submodule.baseChange_map, ← Submodule.map_comp, hcomp,
    Submodule.map_comp, QuiverHeckeAlgebra.map_baseChange_gradedPiece, gradedPiece_def]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
