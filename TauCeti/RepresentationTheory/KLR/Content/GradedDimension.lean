/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Basis
public import TauCeti.RepresentationTheory.KLR.Content.GradedFinite
public import TauCeti.RepresentationTheory.KLR.GradedDimension
import TauCeti.Algebra.Module.GradedModule.Basis

/-!
# Graded dimensions of fixed-content quiver Hecke algebras

For homogeneous parameters, the fixed-content algebra `R(ν)` has the homogeneous basis
`ψ_(ω w) y^a e(i)` over permutations `w`, dot exponents `a` and sequences `i` of content `ν`. Hence:

* every homogeneous piece of `R(ν)` is free over the coefficient ring
  (`QuiverHeckeAlgebra.instFreeContentGradedPiece`), of rank the number of normal forms of
  content `ν` in that degree (`QuiverHeckeAlgebra.finrank_contentGradedPiece`);
* over a nonzero ring the Laurent-series graded dimension of `R(ν)` is
  `∑_(w, i ∈ Seq(ν)) q ^ deg(w, i) * ∏ r, (1 - q ^ (2 d_(i_r)))⁻¹`
  (`QuiverHeckeAlgebra.gradedDimensionSeries_contentGradedPiece_eq_sum`).

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
-/

public section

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

variable [Fact P.IsHomogeneous]

/-- For homogeneous parameters, every homogeneous piece of a fixed-content algebra `R(ν)` is free
over the coefficient ring. -/
instance instFreeContentGradedPiece (d : ℤ) :
    Module.Free k (contentGradedPiece P (n := n) ν d) := by
  let cs := permCoxeterSystem n
  have h := Module.Free.of_basis
    ((InternalGrading.ofDecomposition (contentGradedPiece P (n := n) ν)).basisPiece
      (contentBasisOfReducedWords P n ν cs.reducedWord cs.isReduced_reducedWord
        cs.wordProd_reducedWord) _ (fun x => by
          rw [InternalGrading.ofDecomposition_piece]
          exact contentBasisOfReducedWords_mem_contentGradedPiece P n ν _ _ _ x) d)
  rwa [InternalGrading.ofDecomposition_piece] at h

/-- For homogeneous parameters, the rank of the piece of degree `d` of a fixed-content algebra
`R(ν)` over a nonzero coefficient ring is the number of triples `(w, a, i)`, with `i` of
content `ν`, whose normal form `ψ_w y^a e(i)` has degree `d`. -/
theorem finrank_contentGradedPiece [Nontrivial k] (d : ℤ) :
    Module.finrank k (contentGradedPiece P (n := n) ν d) =
      Nat.card {x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × {i : Fin n → I // content i = ν} //
        A.permutationDegree x.1 x.2.2 +
          Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2.val r)) x.2.1 = d} := by
  let cs := permCoxeterSystem n
  have h := (InternalGrading.ofDecomposition
    (contentGradedPiece P (n := n) ν)).finrank_piece_eq_card_basis
    (contentBasisOfReducedWords P n ν cs.reducedWord cs.isReduced_reducedWord
      cs.wordProd_reducedWord) _ (fun x => by
        rw [InternalGrading.ofDecomposition_piece]
        exact contentBasisOfReducedWords_mem_contentGradedPiece P n ν _ _ _ x) d
  rwa [InternalGrading.ofDecomposition_piece] at h

/-- For homogeneous parameters, the homogeneous pieces of a fixed-content algebra `R(ν)` are
finite free and vanish in sufficiently negative degree. -/
theorem hasLaurentSeriesSupport_contentGradedPiece :
    HasLaurentSeriesSupport k (fun d => contentGradedPiece P (n := n) ν d) := by
  obtain ⟨N, hN⟩ := exists_forall_lt_contentGradedPiece_eq_bot P (n := n) ν
  refine ⟨fun d => inferInstance, fun d => inferInstance, N, fun d hd => ?_⟩
  rw [hN d hd]
  infer_instance

/-- **Graded dimension of a fixed-content quiver Hecke algebra.** For homogeneous parameters, the
Laurent-series graded dimension of `R(ν)` over a nonzero coefficient ring is
`∑_(w, i) q ^ deg(w, i) * ∏ r, (1 - q ^ (2 d_(i_r)))⁻¹`, the sum over permutations `w` and
sequences `i` of content `ν`, where `deg(w, i)` is the degree of the crossing permutation `w` on
the source sequence `i`. -/
theorem gradedDimensionSeries_contentGradedPiece_eq_sum [Nontrivial k]
    (h : HasLaurentSeriesSupport k (fun d => contentGradedPiece P (n := n) ν d)) :
    gradedDimensionSeries k _ h = ∑ w : Equiv.Perm (Fin n), ∑ i : {i : Fin n → I // content i = ν},
      HahnSeries.single (A.permutationDegree w i) 1 *
        ∏ r, Ring.inverse (1 - HahnSeries.single (2 * A.symmetrizer (i.val r) : ℤ) (1 : ℤ)) := by
  let cs := permCoxeterSystem n
  -- Regroup the basis index `(w, a, i)` as `((w, i), a)`.
  let e : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × {i : Fin n → I // content i = ν} ≃
      (Equiv.Perm (Fin n) × {i : Fin n → I // content i = ν}) × (Fin n →₀ ℕ) :=
    ⟨fun x => ((x.1, x.2.2), x.2.1), fun x => (x.1.1, x.2, x.1.2), fun _ => rfl, fun _ => rfl⟩
  rw [gradedDimensionSeries_eq_sum_of_basis _
    ((contentBasisOfReducedWords P n ν cs.reducedWord cs.isReduced_reducedWord
      cs.wordProd_reducedWord).reindex e) (fun x => A.permutationDegree x.1 x.2)
    (fun x r => 2 * A.symmetrizer (x.2.val r))
    (fun _ _ => Nat.mul_pos two_pos (A.symmetrizer_pos _))
    (fun x => by
      rw [Module.Basis.reindex_apply]
      exact contentBasisOfReducedWords_mem_contentGradedPiece P n ν _ _ _ (e.symm x)) h,
    Fintype.sum_prod_type]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

end TauCeti.KLR.QuiverHeckeAlgebra
