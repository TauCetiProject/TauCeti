/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Basis
public import TauCeti.RepresentationTheory.KLR.Content.Graded.Finite
public import TauCeti.RepresentationTheory.KLR.Graded.Dimension
import TauCeti.Algebra.Module.GradedModule.Basis

/-!
# Graded dimensions of fixed-content quiver Hecke algebras

The fixed-content algebra `R(ν)` has the homogeneous basis `ψ_(ω w) y^a e(i)` over permutations
`w`, dot exponents `a` and sequences `i` of content `ν`. When its homogeneous spans form a
direct-sum decomposition, in particular for homogeneous parameters:

* every homogeneous piece of `R(ν)` is free over the coefficient ring
  (`QuiverHeckeAlgebra.instFreeContentGradedPiece`), of rank over a nonzero coefficient ring the
  number of normal forms of content `ν` in that degree
  (`QuiverHeckeAlgebra.finrank_contentGradedPiece`);
* over a nonzero ring the Laurent-series graded dimension of `R(ν)` is
  `∑_(w, i ∈ Seq(ν)) q ^ deg(w, i) * ∏ r, (1 - q ^ (2 d_(i_r)))⁻¹`
  (`QuiverHeckeAlgebra.gradedDimensionSeries_contentGradedPiece_eq_sum`).

The pieces then also have Laurent-series support
(`QuiverHeckeAlgebra.hasLaurentSeriesSupport_contentGradedPiece`).

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
-/

public section

open Sym (content)

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (ν : I →₀ ℕ)

/-- A vector of the fixed-content quiver Hecke basis for reduced expressions `ω` is homogeneous
of the degree of its crossing permutation on its source sequence plus the degree of its dots. -/
theorem contentBasisOfReducedWords_mem_contentGradedPiece
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × {i : Fin n → I // content i = ν}) :
    contentBasisOfReducedWords P n ν ω hω hprod x ∈ contentGradedPiece P ν
      (A.permutationDegree x.1 x.2.2 +
        Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2.val r)) x.2.1) := by
  have hx := basisOfReducedWords_mem_gradedPiece P n ω hω hprod (x.1, x.2.1, x.2.2.val)
  rw [basisOfReducedWords_apply] at hx
  rwa [mem_contentGradedPiece_iff, contentBasisOfReducedWords_apply, val_contentNormalForm]

section Decomposition

variable [DirectSum.Decomposition (contentGradedPiece P (n := n) ν)]

/-- When its homogeneous spans form a decomposition, the normal forms `ψ_w y^a e(i)` of degree
`d` with `i` of content `ν`, for the chosen reduced expressions of `permCoxeterSystem n`, form a
basis of the piece of degree `d` of a fixed-content algebra `R(ν)`. -/
def contentGradedPieceBasis (d : ℤ) :
    Module.Basis {x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × {i : Fin n → I // content i = ν} //
      A.permutationDegree x.1 x.2.2 +
        Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2.val r)) x.2.1 = d} k
      (contentGradedPiece P (n := n) ν d) :=
  let cs := permCoxeterSystem n
  Module.Basis.decompositionPiece
    (contentBasisOfReducedWords P n ν cs.reducedWord cs.isReduced_reducedWord
      cs.wordProd_reducedWord) _ _
    (contentBasisOfReducedWords_mem_contentGradedPiece P n ν _ _ _) d

/-- The basis of a homogeneous piece of `R(ν)` consists of the fixed-content quiver Hecke basis
vectors of that degree. -/
@[simp]
theorem coe_contentGradedPieceBasis_apply (d : ℤ) (x) :
    (contentGradedPieceBasis P n ν d x :
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) =
      contentBasisOfReducedWords P n ν (permCoxeterSystem n).reducedWord
        (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord
        x.val :=
  Module.Basis.coe_decompositionPiece_apply _ _ _ _ _ _

/-- When its homogeneous spans form a decomposition, every homogeneous piece of a fixed-content
algebra `R(ν)` is free over the coefficient ring. -/
instance instFreeContentGradedPiece (d : ℤ) :
    Module.Free k (contentGradedPiece P (n := n) ν d) :=
  .of_basis (contentGradedPieceBasis P n ν d)

/-- When its homogeneous spans form a decomposition, the rank of the piece of degree `d` of a
fixed-content algebra `R(ν)` over a nonzero coefficient ring is the number of triples `(w, a, i)`,
with `i` of content `ν`, whose normal form `ψ_w y^a e(i)` has degree `d`. -/
theorem finrank_contentGradedPiece [Nontrivial k] (d : ℤ) :
    Module.finrank k (contentGradedPiece P (n := n) ν d) =
      Nat.card {x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × {i : Fin n → I // content i = ν} //
        A.permutationDegree x.1 x.2.2 +
          Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2.val r)) x.2.1 = d} :=
  Module.finrank_eq_nat_card_basis (contentGradedPieceBasis P n ν d)

/-- When its homogeneous spans form a decomposition, the homogeneous pieces of a fixed-content
algebra `R(ν)` are finite free and vanish in sufficiently negative degree. -/
theorem hasLaurentSeriesSupport_contentGradedPiece :
    HasLaurentSeriesSupport k (fun d => contentGradedPiece P (n := n) ν d) :=
  let cs := permCoxeterSystem n
  hasLaurentSeriesSupport_of_normalFormBasis _ _ Subtype.val
    (contentBasisOfReducedWords P n ν cs.reducedWord cs.isReduced_reducedWord
      cs.wordProd_reducedWord)
    (contentBasisOfReducedWords_mem_contentGradedPiece P n ν _ _ _)

/-- **Graded dimension of a fixed-content quiver Hecke algebra.** When the homogeneous spans of
`R(ν)` form a decomposition, its Laurent-series graded dimension over a nonzero coefficient ring is
`∑_(w, i) q ^ deg(w, i) * ∏ r, (1 - q ^ (2 d_(i_r)))⁻¹`, the sum over permutations `w` and
sequences `i` of content `ν`, where `deg(w, i)` is the degree of the crossing permutation `w` on
the source sequence `i`. -/
theorem gradedDimensionSeries_contentGradedPiece_eq_sum [Nontrivial k]
    (h : HasLaurentSeriesSupport k (fun d => contentGradedPiece P (n := n) ν d)) :
    gradedDimensionSeries k _ h = ∑ w : Equiv.Perm (Fin n), ∑ i : {i : Fin n → I // content i = ν},
      HahnSeries.single (A.permutationDegree w i) 1 *
        ∏ r, Ring.inverse (1 - HahnSeries.single (2 * A.symmetrizer (i.val r) : ℤ) (1 : ℤ)) := by
  let cs := permCoxeterSystem n
  exact gradedDimensionSeries_eq_sum_of_normalFormBasis _ _ Subtype.val
    (contentBasisOfReducedWords P n ν cs.reducedWord cs.isReduced_reducedWord
      cs.wordProd_reducedWord)
    (contentBasisOfReducedWords_mem_contentGradedPiece P n ν _ _ _) h

end Decomposition

end TauCeti.KLR.QuiverHeckeAlgebra
