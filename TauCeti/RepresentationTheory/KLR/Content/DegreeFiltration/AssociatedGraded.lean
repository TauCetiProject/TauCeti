/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.DegreeFiltration.Basic
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.PBW
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Corner
import TauCeti.Algebra.GradedFunLike

/-!
# The degree associated graded of a fixed-content quiver Hecke algebra

For filtered parameters, the associated graded of a content block is the block of the same
content for the homogeneous part of the parameters. The comparison on the strand algebra
takes the content idempotent to its degree-zero symbol, so it restricts to the required
isomorphism by compression. This works over any commutative coefficient ring and for arbitrary
colour sets, using the presentation on the finite support of the content.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3.
-/

public section

noncomputable section

open IsIdempotentElem MvPolynomial TauCeti.laurentCoeffSubalgebra

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

private local instance (ν : I →₀ ℕ) :
    Fact (contentIdempotent (P := P) (n := n) ν ∈ degreeFiltration P n 0) :=
  ⟨contentIdempotent_mem_degreeFiltration ν⟩

/-- The unit of a content block belongs to degree at most one. -/
theorem one_mem_contentDegreeFiltration_one (ν : I →₀ ℕ) :
    1 ∈ contentDegreeFiltration (P := P) (n := n) ν 1 :=
  (isIdempotentElem_contentIdempotent ν).one_mem_grading_one _
    (one_mem_degreeFiltration_one P n)

/-- The associated graded algebra for the degree filtration of a content block. -/
abbrev ContentDegreeAssociatedGraded (P : Parameters A k) (n : ℕ) (ν : I →₀ ℕ) :=
  AssociatedGraded (contentDegreeFiltration (P := P) (n := n) ν)
    (one_mem_contentDegreeFiltration_one ν)

variable (ν : I →₀ ℕ)

private theorem toDegreeAssociatedGraded_contentIdempotent (hP : P.IsFiltered) :
    toDegreeAssociatedGraded n hP (contentIdempotent ν) =
      symbol (degreeFiltration P n) (one_mem_degreeFiltration_one P n) 0
        ⟨contentIdempotent ν, contentIdempotent_mem_degreeFiltration ν⟩ := by
  rw [← totalSymbol_of_mem _ (contentIdempotent_mem_degreeFiltration ν)]
  simp only [contentIdempotent_def, map_sum, toDegreeAssociatedGraded_e,
    ← totalSymbol_of_mem _ (e_mem_degreeFiltration _),
    totalSymbol_sum _ _ (fun i _ ↦ e_mem_degreeFiltration i)]

private def contentDegreeComparison (hP : P.IsFiltered) :
    QuiverHeckeAlgebra P.homogeneousPart n →ₐ[k] ContentDegreeAssociatedGraded P n ν :=
  ((isIdempotentElem_contentIdempotent ν).associatedGradedCompress
      (isMulCentral_contentIdempotent ν) (degreeFiltration P n)
        (one_mem_degreeFiltration_one P n)).comp (toDegreeAssociatedGraded n hP)

/-- The ambient degree comparison followed by compression sends the source content
idempotent to the unit of the associated graded of the block. -/
private theorem contentDegreeComparison_contentIdempotent (hP : P.IsFiltered) :
    contentDegreeComparison (n := n) ν hP (contentIdempotent ν) = 1 := by
  rw [contentDegreeComparison, AlgHom.comp_apply, toDegreeAssociatedGraded_contentIdempotent,
    IsIdempotentElem.associatedGradedCompress_symbol_self]

private theorem contentDegreeComparison_injective_on_corner (hP : P.IsFiltered)
    (x : (isIdempotentElem_contentIdempotent (P := P.homogeneousPart) (n := n) ν).Corner)
    (hx : contentDegreeComparison ν hP x.val = 0) : x = 0 := by
  rw [contentDegreeComparison, AlgHom.comp_apply, associatedGradedCompress_eq_zero_iff,
    ← toDegreeAssociatedGraded_contentIdempotent ν hP, ← map_mul,
    IsIdempotentElem.mul_corner_val] at hx
  exact Subtype.ext ((toDegreeAssociatedGraded_injective hP).eq_iff.mp (hx.trans (map_zero _).symm))

private def contentDegreeComparisonCorner (hP : P.IsFiltered) :
    (isIdempotentElem_contentIdempotent (P := P.homogeneousPart) (n := n) ν).Corner →ₐ[k]
      ContentDegreeAssociatedGraded P n ν :=
  (isIdempotentElem_contentIdempotent ν).restrictCorner (contentDegreeComparison ν hP)
    (contentDegreeComparison_contentIdempotent ν hP)

private theorem contentDegreeComparisonCorner_bijective (hP : P.IsFiltered) :
    Function.Bijective (contentDegreeComparisonCorner (n := n) ν hP) := by
  constructor
  · refine (injective_iff_map_eq_zero (contentDegreeComparisonCorner (n := n) ν hP)).mpr ?_
    intro a ha
    rw [contentDegreeComparisonCorner, restrictCorner_apply] at ha
    exact contentDegreeComparison_injective_on_corner ν hP a ha
  · intro x
    have hs := (isIdempotentElem_contentIdempotent ν).associatedGradedCompress_surjective
      (isMulCentral_contentIdempotent ν) (degreeFiltration P n) (one_mem_degreeFiltration_one P n)
    obtain ⟨b, rfl⟩ := hs x
    obtain ⟨a, rfl⟩ := toDegreeAssociatedGraded_surjective hP b
    refine ⟨(isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν) a, ?_⟩
    rw [contentDegreeComparisonCorner, restrictCorner_compressAlgHom, contentDegreeComparison,
      AlgHom.comp_apply]

/-- For filtered parameters, the block for the homogeneous part of the parameters is
isomorphic to the associated graded of the filtered block. -/
def contentDegreeAssociatedGradedEquiv (hP : P.IsFiltered) :
    (isIdempotentElem_contentIdempotent (P := P.homogeneousPart) (n := n) ν).Corner ≃ₐ[k]
      ContentDegreeAssociatedGraded P n ν :=
  AlgEquiv.ofBijective (contentDegreeComparisonCorner ν hP)
    (contentDegreeComparisonCorner_bijective ν hP)

private theorem contentDegreeAssociatedGradedEquiv_apply (hP : P.IsFiltered)
    (x : (isIdempotentElem_contentIdempotent (P := P.homogeneousPart) (n := n) ν).Corner) :
    contentDegreeAssociatedGradedEquiv ν hP x = contentDegreeComparison ν hP x.val := by
  rw [contentDegreeAssociatedGradedEquiv, AlgEquiv.ofBijective_apply,
    contentDegreeComparisonCorner, restrictCorner_apply]

/-- The fixed-content comparison sends a homogeneous normal form to the symbol of the same
normal form in the filtered block, for any choice of crossing word. -/
@[simp]
theorem contentDegreeAssociatedGradedEquiv_contentNormalForm (hP : P.IsFiltered)
    (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ) (i : {i : Fin n → I // content i = ν}) :
    contentDegreeAssociatedGradedEquiv ν hP (contentNormalForm ν τ a i) =
      totalSymbol (contentDegreeFiltration (P := P) (n := n) ν)
        (one_mem_contentDegreeFiltration_one ν)
        (A.wordDegree τ i.val + Finsupp.weight (fun r ↦ 2 * A.symmetrizer (i.val r)) a)
        (contentNormalForm ν τ a i) := by
  rw [contentDegreeAssociatedGradedEquiv_apply, contentDegreeComparison, AlgHom.comp_apply,
    val_contentNormalForm, toDegreeAssociatedGraded_psi_prod_mul_monomial_mul_e]
  have h := contentNormalForm_mem_contentDegreeFiltration (P := P) ν τ a i
  have ha := (IsIdempotentElem.mem_grading_iff _ _ _ _).mp h
  rw [← val_contentNormalForm (P := P) ν τ a i, totalSymbol_of_mem _ ha,
    associatedGradedCompress_symbol, totalSymbol_of_mem _ h]
  congr 1
  apply Subtype.ext
  exact (isIdempotentElem_contentIdempotent ν).compress_val (contentNormalForm ν τ a i)

/-- The comparison preserves and reflects homogeneous degree in the content block. -/
@[simp]
theorem contentDegreeAssociatedGradedEquiv_mem_gradedPiece_iff (hP : P.IsFiltered)
    {d : ℤ}
    {x : (isIdempotentElem_contentIdempotent (P := P.homogeneousPart) (n := n) ν).Corner} :
    contentDegreeAssociatedGradedEquiv ν hP x ∈
        laurentCoeffSubalgebra.gradedPiece (contentDegreeFiltration ν)
          (one_mem_contentDegreeFiltration_one ν) d ↔
      x ∈ contentGradedPiece P.homogeneousPart ν d := by
  refine Graded.map_mem_iff_of_injective_of_map_mem (contentGradedPiece P.homogeneousPart ν)
    (laurentCoeffSubalgebra.gradedPiece (contentDegreeFiltration ν)
      (one_mem_contentDegreeFiltration_one ν)) (contentDegreeAssociatedGradedEquiv (n := n) ν hP)
    (contentDegreeAssociatedGradedEquiv (n := n) ν hP).injective ?_
  intro j z hz
  rw [contentDegreeAssociatedGradedEquiv_apply, contentDegreeComparison, AlgHom.comp_apply]
  exact (isIdempotentElem_contentIdempotent ν).associatedGradedCompress_mem_gradedPiece
    (isMulCentral_contentIdempotent ν) (degreeFiltration P n) (one_mem_degreeFiltration_one P n)
    ((toDegreeAssociatedGraded_mem_gradedPiece_iff hP).mpr
      ((mem_contentGradedPiece_iff _ _ _ _).mp hz))

end QuiverHeckeAlgebra

namespace ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (ν : I →₀ ℕ)

/-- The degree associated graded for the fixed-content algebra on an arbitrary colour type,
computed on the finite support of the content. -/
abbrev DegreeAssociatedGraded :=
  QuiverHeckeAlgebra.ContentDegreeAssociatedGraded
    (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) ν.degree
    (ν.subtypeDomain (· ∈ ν.support))

/-- The degree associated graded of a fixed-content algebra over any colour type is the
fixed-content algebra for the homogeneous part of the parameters. -/
def degreeAssociatedGradedEquiv (hP : P.IsFiltered) :
    ContentQuiverHeckeAlgebra P.homogeneousPart ν ≃ₐ[k] DegreeAssociatedGraded P ν :=
  (AlgEquiv.cast
    (A := fun Q ↦ (isIdempotentElem_contentIdempotent (P := Q) (n := ν.degree)
      (ν.subtypeDomain (· ∈ ν.support))).Corner)
    (P.homogeneousPart_restrict (Function.Embedding.subtype (· ∈ ν.support))).symm).trans
    (contentDegreeAssociatedGradedEquiv (ν.subtypeDomain (· ∈ ν.support))
      (hP.restrict (Function.Embedding.subtype (· ∈ ν.support))))

private theorem cast_mem_contentGradedPiece_iff {J : Type*} [Fintype J] [DecidableEq J]
    {D : SymmetrizableDatum J} {Q Q' : Parameters D k} {n : ℕ} (μ : J →₀ ℕ)
    (h : Q = Q') {d : ℤ} {x : (isIdempotentElem_contentIdempotent (P := Q) (n := n) μ).Corner} :
    (AlgEquiv.cast (R := k)
      (A := fun T ↦ (isIdempotentElem_contentIdempotent (P := T) (n := n) μ).Corner) h) x ∈
        contentGradedPiece Q' μ d ↔ x ∈ contentGradedPiece Q μ d := by
  subst Q'
  simp

/-- The arbitrary-colour comparison preserves and reflects homogeneous degree on the
finite support of the content. -/
@[simp]
theorem degreeAssociatedGradedEquiv_mem_gradedPiece_iff (hP : P.IsFiltered)
    {d : ℤ} {x : ContentQuiverHeckeAlgebra P.homogeneousPart ν} :
    degreeAssociatedGradedEquiv P ν hP x ∈
        laurentCoeffSubalgebra.gradedPiece
          (contentDegreeFiltration (P := P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
            (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support)))
          (one_mem_contentDegreeFiltration_one _) d ↔
      x ∈ contentGradedPiece
        (P.homogeneousPart.restrict (Function.Embedding.subtype (· ∈ ν.support)))
        (ν.subtypeDomain (· ∈ ν.support)) d := by
  rw [degreeAssociatedGradedEquiv, AlgEquiv.trans_apply,
    contentDegreeAssociatedGradedEquiv_mem_gradedPiece_iff, cast_mem_contentGradedPiece_iff]

end ContentQuiverHeckeAlgebra

end TauCeti.KLR
