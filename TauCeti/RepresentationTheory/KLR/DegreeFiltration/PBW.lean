/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Symbols
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Basis

/-!
# The associated graded of the degree filtration is the homogeneous quiver Hecke algebra

For filtered parameters `P`, the comparison map
`TauCeti.KLR.QuiverHeckeAlgebra.toDegreeAssociatedGraded` from the quiver Hecke algebra of the
homogeneous part `P.homogeneousPart` onto the associated graded algebra of the degree filtration
of `R(P)` is an isomorphism, over every commutative ring.

Choose a reduced expression for each permutation. The comparison map sends the basis vector
`ψ_w y^a e(i)` of `R(P.homogeneousPart)` to the symbol of the basis vector `ψ_w y^a e(i)` of
`R(P)` in its degree. By filtered straightening, each stage of the degree filtration of `R(P)` is
spanned by the basis vectors of degree at most its bound, so these symbols are linearly
independent; this is the injectivity. Surjectivity was proved with the comparison map. The
isomorphism matches the grading of `R(P.homogeneousPart)` with the symbol grading.

Hence a filtered quiver Hecke algebra is a filtered deformation of the homogeneous one: it has the
same graded size, and the symbols of the quiver Hecke basis of `R(P)` form a basis of its
associated graded algebra.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.degreeAssociatedGradedEquiv`: the isomorphism
  `R(P.homogeneousPart) ≃ gr R(P)`.
* `TauCeti.KLR.QuiverHeckeAlgebra.degreeAssociatedGradedBasis`: the basis of `gr R(P)` given by
  the symbols of the quiver Hecke basis.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.toDegreeAssociatedGraded_injective`: the comparison map is
  injective.
* `TauCeti.KLR.QuiverHeckeAlgebra.toDegreeAssociatedGraded_mem_gradedPiece_iff`: an element is
  homogeneous of degree `d` exactly when its image is.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3.
-/

public section

noncomputable section

open MvPolynomial TauCeti.laurentCoeffSubalgebra

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The degree of the quiver Hecke basis vector `ψ_w y^a e(i)` indexed by `(w, a, i)`. -/
private abbrev basisDegree (A : SymmetrizableDatum I)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) : ℤ :=
  A.permutationDegree x.1 x.2.2 + Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1

variable (hP : P.IsFiltered)

include hP in
/-- For filtered parameters, each stage of the degree filtration is spanned by the basis vectors
of degree at most its bound. -/
private theorem span_basisOfReducedWords_eq_degreeFiltration
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (d : ℤ) :
    Submodule.span k (basisOfReducedWords P n ω hω hprod '' {x | basisDegree A x ≤ d}) =
      degreeFiltration P n d := by
  rw [degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP ω hω hprod d]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, a, i⟩, hd, rfl⟩
    exact ⟨w, a, i, hd, (basisOfReducedWords_apply P n _ _ _ (w, a, i)).symm⟩
  · rintro ⟨w, a, i, hd, rfl⟩
    exact ⟨(w, a, i), hd, basisOfReducedWords_apply P n _ _ _ (w, a, i)⟩

/-- The comparison map sends the quiver Hecke basis vector `ψ_w y^a e(i)` of the homogeneous
part to the symbol, in its degree, of the basis vector `ψ_w y^a e(i)` of `R(P)` for the same
reduced expressions. -/
theorem toDegreeAssociatedGraded_basisOfReducedWords
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :
    toDegreeAssociatedGraded n hP (basisOfReducedWords P.homogeneousPart n ω hω hprod x) =
      totalSymbol (degreeFiltration P n) (one_mem_degreeFiltration_one P n)
        (A.permutationDegree x.1 x.2.2 +
          Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1)
        (basisOfReducedWords P n ω hω hprod x) := by
  rw [basisOfReducedWords_apply, basisOfReducedWords_apply,
    toDegreeAssociatedGraded_psi_prod_mul_monomial_mul_e,
    A.wordDegree_eq_permutationDegree _ (hω x.1), hprod]

/-- **Injectivity of the degree comparison.** For filtered parameters, the comparison map from
the quiver Hecke algebra of the homogeneous part to the associated graded algebra of the degree
filtration is injective: it sends a basis to the symbols of a basis adapted to the filtration. -/
theorem toDegreeAssociatedGraded_injective :
    Function.Injective (toDegreeAssociatedGraded n hP) := by
  let ω := (permCoxeterSystem n).reducedWord
  have hω := (permCoxeterSystem n).isReduced_reducedWord
  have hprod := (permCoxeterSystem n).wordProd_reducedWord
  set b := basisOfReducedWords P.homogeneousPart n ω hω hprod
  have hli : LinearIndependent k (toDegreeAssociatedGraded n hP ∘ b) := by
    convert linearIndependent_totalSymbol (one_mem_degreeFiltration_one P n)
      (basisOfReducedWords P n ω hω hprod).linearIndependent (basisDegree A)
      (span_basisOfReducedWords_eq_degreeFiltration hP ω hω hprod) using 1
    funext x
    exact toDegreeAssociatedGraded_basisOfReducedWords hP ω hω hprod x
  have h := b.injective_constr_of_linearIndependent (R₂ := k)
    (v := fun x => (toDegreeAssociatedGraded n hP).toLinearMap (b x)) hli
  rwa [b.constr_self k (toDegreeAssociatedGraded n hP).toLinearMap] at h

variable (n) in
/-- **The associated graded of the degree filtration.** For filtered parameters, the associated
graded algebra of the degree filtration of the quiver Hecke algebra is the quiver Hecke algebra of
the homogeneous part of the parameters, over every commutative ring. -/
def degreeAssociatedGradedEquiv :
    QuiverHeckeAlgebra P.homogeneousPart n ≃ₐ[k] DegreeAssociatedGraded P n :=
  AlgEquiv.ofBijective (toDegreeAssociatedGraded n hP)
    ⟨toDegreeAssociatedGraded_injective hP, toDegreeAssociatedGraded_surjective hP⟩

/-- The isomorphism with the associated graded algebra is the comparison map. -/
@[simp]
theorem degreeAssociatedGradedEquiv_apply (x : QuiverHeckeAlgebra P.homogeneousPart n) :
    degreeAssociatedGradedEquiv n hP x = toDegreeAssociatedGraded n hP x :=
  AlgEquiv.ofBijective_apply _ _ x

/-- The algebra homomorphism underlying the isomorphism is the comparison map. -/
@[simp]
theorem degreeAssociatedGradedEquiv_toAlgHom :
    (degreeAssociatedGradedEquiv n hP).toAlgHom = toDegreeAssociatedGraded n hP :=
  (rfl)

/-- The inverse isomorphism cancels the comparison map. -/
@[simp]
theorem degreeAssociatedGradedEquiv_symm_toDegreeAssociatedGraded
    (x : QuiverHeckeAlgebra P.homogeneousPart n) :
    (degreeAssociatedGradedEquiv n hP).symm (toDegreeAssociatedGraded n hP x) = x := by
  rw [← degreeAssociatedGradedEquiv_apply, AlgEquiv.symm_apply_apply]

/-- The comparison map cancels the inverse isomorphism. -/
@[simp]
theorem toDegreeAssociatedGraded_degreeAssociatedGradedEquiv_symm
    (x : DegreeAssociatedGraded P n) :
    toDegreeAssociatedGraded n hP ((degreeAssociatedGradedEquiv n hP).symm x) = x := by
  rw [← degreeAssociatedGradedEquiv_apply, AlgEquiv.apply_symm_apply]

/-- **The comparison is a graded isomorphism.** An element of the quiver Hecke algebra of the
homogeneous part has degree `d` exactly when its image in the associated graded algebra lies in
the degree `d` piece of the symbol grading. -/
theorem toDegreeAssociatedGraded_mem_gradedPiece_iff {d : ℤ}
    {x : QuiverHeckeAlgebra P.homogeneousPart n} :
    toDegreeAssociatedGraded n hP x ∈
        laurentCoeffSubalgebra.gradedPiece (degreeFiltration P n)
          (one_mem_degreeFiltration_one P n) d ↔
      x ∈ gradedPiece P.homogeneousPart n d := by
  refine ⟨fun hx => ?_, fun hx => (laurentCoeffSubalgebra.mem_gradedPiece_iff _).mpr
    (toDegreeAssociatedGraded_mem_range_symbol hP hx)⟩
  -- The degree `d` piece is spanned by images of homogeneous normal forms of degree `d`.
  have hle : laurentCoeffSubalgebra.gradedPiece (degreeFiltration P n)
      (one_mem_degreeFiltration_one P n) d ≤
      (gradedPiece P.homogeneousPart n d).map (toDegreeAssociatedGraded n hP).toLinearMap := by
    rw [degreeAssociatedGraded_gradedPiece_eq_span hP (permCoxeterSystem n).reducedWord
      (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord d,
      Submodule.span_le]
    rintro _ ⟨w, a, i, rfl, rfl⟩
    have hdeg : A.wordDegree ((permCoxeterSystem n).reducedWord w) i =
        A.permutationDegree w i := by
      rw [A.wordDegree_eq_permutationDegree _ ((permCoxeterSystem n).isReduced_reducedWord w),
        (permCoxeterSystem n).wordProd_reducedWord]
    have hmem := psi_prod_mul_monomial_mul_e_mem_gradedPiece P.homogeneousPart
      ((permCoxeterSystem n).reducedWord w) a i
    rw [hdeg] at hmem
    refine ⟨_, hmem, ?_⟩
    rw [AlgHom.toLinearMap_apply, toDegreeAssociatedGraded_psi_prod_mul_monomial_mul_e, hdeg]
  obtain ⟨z, hz, hzx⟩ := hle hx
  rwa [← toDegreeAssociatedGraded_injective hP hzx]

variable (n) in
/-- **The symbol basis of the associated graded algebra.** For any choice of reduced expressions,
the symbols of the quiver Hecke basis vectors `ψ_w y^a e(i)` of `R(P)` in their degrees form a
basis of the associated graded algebra of the degree filtration. It is the quiver Hecke basis of
the homogeneous part for the same reduced expressions, carried across the isomorphism with the
associated graded algebra. Unlike for the crossing filtration, the symbols depend on the reduced
expressions, since the braid relations of the homogeneous part keep their correction terms. -/
def degreeAssociatedGradedBasis (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) :
    Module.Basis (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) k
      (DegreeAssociatedGraded P n) :=
  (basisOfReducedWords P.homogeneousPart n ω hω hprod).map
    (degreeAssociatedGradedEquiv n hP).toLinearEquiv

/-- The symbol basis vector indexed by `(w, a, i)` is the symbol, in its degree, of the quiver
Hecke basis vector `ψ_w y^a e(i)` of `R(P)`. -/
@[simp]
theorem degreeAssociatedGradedBasis_apply (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :
    degreeAssociatedGradedBasis n hP ω hω hprod x =
      totalSymbol (degreeFiltration P n) (one_mem_degreeFiltration_one P n)
        (A.permutationDegree x.1 x.2.2 +
          Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1)
        (basisOfReducedWords P n ω hω hprod x) := by
  rw [degreeAssociatedGradedBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    degreeAssociatedGradedEquiv_apply, toDegreeAssociatedGraded_basisOfReducedWords]

end TauCeti.KLR.QuiverHeckeAlgebra
