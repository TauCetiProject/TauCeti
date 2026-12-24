/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Corner.Basis
public import TauCeti.RepresentationTheory.KLR.DiagramForm.Basic
public import TauCeti.RepresentationTheory.KLR.Graded.Dimension
import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# Graded dimensions of sequence corners

For homogeneous parameters the corner `e(j) Rₙ e(i)` inherits the grading of the algebra.
Every permissible crossing permutation contributes a shifted polynomial Hilbert series, using
the dot weights on its source sequence `i`. Their sum is the diagram form of Khovanov and Lauda,
*A diagrammatic approach to categorification of quantum groups I*, §2.3, evaluated on the two
words of colours.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open scoped LaurentPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}
  [DirectSum.Decomposition (gradedPiece P n)]
  (i j : Fin n → I)

private theorem isHomogeneous_sequenceCorner :
    DirectSum.SetLike.IsHomogeneous (InternalGrading.ofDecomposition (gradedPiece P n)).piece
      (cornerSubmodule k (e (P := P) j) (e i)) := by
  let G := InternalGrading.ofDecomposition (gradedPiece P n)
  have h : LinearMap.IsHomogeneous (LinearMap.mulLeftRight k (e (P := P) j, e i))
      G.piece G.piece (0 : ℤ) := by
    rw [LinearMap.isHomogeneous_def]
    intro d x hx
    simp only [G, InternalGrading.ofDecomposition_piece] at hx ⊢
    simpa only [LinearMap.mulLeftRight_apply, zero_add, add_zero] using
      SetLike.mul_mem_graded (SetLike.mul_mem_graded (e_mem_gradedPiece P j) hx)
        (e_mem_gradedPiece P i)
  rw [cornerSubmodule_def]
  exact h.isHomogeneous_range

/-- The grading of the sequence corner is inherited from the algebra, since the two sequence
idempotents are homogeneous of degree zero. -/
def sequenceCornerGrading :
    InternalGrading k (cornerSubmodule k (e (P := P) j) (e i)) ℤ :=
  (InternalGrading.ofDecomposition (gradedPiece P n)).submodule _
    (isHomogeneous_sequenceCorner P i j)

/-- A corner element is homogeneous in the corner precisely when it is homogeneous in the
ambient quiver Hecke algebra. -/
@[simp]
theorem mem_sequenceCornerGrading_piece_iff {d : ℤ}
    {x : cornerSubmodule k (e (P := P) j) (e i)} :
    x ∈ (sequenceCornerGrading P i j).piece d ↔
      (x : QuiverHeckeAlgebra P n) ∈ gradedPiece P n d := by
  rw [sequenceCornerGrading, InternalGrading.submodule_piece, Submodule.mem_comap,
    LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    InternalGrading.ofDecomposition_piece]

/-- A normal form in the sequence corner has the degree of its crossing permutation plus
the weighted degree of its dot monomial. -/
theorem sequenceCornerBasis_mem_piece
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (x : {w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} × (Fin n →₀ ℕ)) :
    sequenceCornerBasis P ω hω hprod i j x ∈ (sequenceCornerGrading P i j).piece
      (A.permutationDegree x.1 i + Finsupp.weight (fun r ↦ 2 * A.symmetrizer (i r)) x.2) := by
  rw [mem_sequenceCornerGrading_piece_iff, coe_sequenceCornerBasis_apply]
  exact basisOfReducedWords_mem_gradedPiece P n ω hω hprod (x.1, x.2, i)

/-- The homogeneous pieces of a sequence corner are finite free and vanish in sufficiently
negative degree. -/
theorem hasLaurentSeriesSupport_sequenceCorner :
    HasLaurentSeriesSupport k (fun d ↦ (sequenceCornerGrading P i j).piece d) :=
  let cs := permCoxeterSystem n
  hasLaurentSeriesSupport_of_basis _ (sequenceCornerBasis P cs.reducedWord
    cs.isReduced_reducedWord cs.wordProd_reducedWord i j)
    (fun w ↦ A.permutationDegree w i) (fun _ r ↦ 2 * A.symmetrizer (i r))
    (fun _ _ ↦ Nat.mul_pos two_pos (A.symmetrizer_pos _))
    (sequenceCornerBasis_mem_piece P i j _ _ _)

/-- The graded dimension of the sequence corner `e(j) Rₙ e(i)` is the diagram pairing of the
word of colours `i` with the word of colours `j`. -/
theorem gradedDimensionSeries_sequenceCorner_eq_diagramForm [Nontrivial k] :
    gradedDimensionSeries k _ (hasLaurentSeriesSupport_sequenceCorner P i j) =
      A.diagramForm (List.ofFn fun a ↦ FreeAlgebra.ι ℤ[T;T⁻¹] (i a)).prod
        (List.ofFn fun a ↦ FreeAlgebra.ι ℤ[T;T⁻¹] (j a)).prod := by
  classical
  let cs := permCoxeterSystem n
  rw [gradedDimensionSeries_eq_sum_of_basis _ (sequenceCornerBasis P cs.reducedWord
    cs.isReduced_reducedWord cs.wordProd_reducedWord i j)
    (fun w ↦ A.permutationDegree w i) (fun _ r ↦ 2 * A.symmetrizer (i r))
    (fun _ _ ↦ Nat.mul_pos two_pos (A.symmetrizer_pos _))
    (sequenceCornerBasis_mem_piece P i j _ _ _)]
  rw [A.diagramForm_prod_ofFn_prod_ofFn, Finset.sum_mul]
  let f (w : Equiv.Perm (Fin n)) :=
    HahnSeries.single (A.permutationDegree w i) (1 : ℤ) * ∏ a, A.strandNorm (i a)
  simpa only [f, SymmetrizableDatum.strandNorm_def, Nat.cast_mul, Nat.cast_ofNat] using
    (Finset.sum_subtype (s := Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦
      ∀ a, j (w a) = i a) (p := fun w : Equiv.Perm (Fin n) ↦ j ∘ ⇑w = i)
      (fun w ↦ by simp [funext_iff, Function.comp_def]) f).symm

end TauCeti.KLR.QuiverHeckeAlgebra
