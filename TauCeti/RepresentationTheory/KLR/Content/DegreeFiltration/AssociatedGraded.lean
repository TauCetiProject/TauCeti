/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.DegreeFiltration.Basic
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Grading
public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.PBW
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Corner
import TauCeti.Algebra.GradedFunLike
import TauCeti.RepresentationTheory.KLR.Content.Basis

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

open Sym (content)

noncomputable section

open IsIdempotentElem MvPolynomial TauCeti.laurentCoeffSubalgebra

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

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

/-- For filtered parameters, the block for the homogeneous part of the parameters is
isomorphic to the associated graded of the filtered block. It is the comparison on the strand
algebra, restricted to the corners at the content idempotent and its symbol. -/
def contentDegreeAssociatedGradedEquiv (hP : P.IsFiltered) :
    (isIdempotentElem_contentIdempotent (P := P.homogeneousPart) (n := n) ν).Corner ≃ₐ[k]
      ContentDegreeAssociatedGraded P n ν :=
  ((isIdempotentElem_contentIdempotent ν).cornerAlgEquiv
    ((isIdempotentElem_contentIdempotent ν).isIdempotentElem_symbol (degreeFiltration P n)
      (one_mem_degreeFiltration_one P n))
    (degreeAssociatedGradedEquiv n hP)
    ((degreeAssociatedGradedEquiv_apply hP _).trans
      (toDegreeAssociatedGraded_contentIdempotent ν hP))).trans
    ((isIdempotentElem_contentIdempotent ν).associatedGradedCornerEquiv
      (isMulCentral_contentIdempotent ν) (degreeFiltration P n) (one_mem_degreeFiltration_one P n))

/-- The fixed-content comparison is the strand-algebra comparison followed by compression. -/
theorem contentDegreeAssociatedGradedEquiv_apply (hP : P.IsFiltered)
    (x : (isIdempotentElem_contentIdempotent (P := P.homogeneousPart) (n := n) ν).Corner) :
    contentDegreeAssociatedGradedEquiv ν hP x =
      (isIdempotentElem_contentIdempotent ν).associatedGradedCompress
        (isMulCentral_contentIdempotent ν) (degreeFiltration P n)
        (one_mem_degreeFiltration_one P n) (toDegreeAssociatedGraded n hP x.val) := by
  rw [contentDegreeAssociatedGradedEquiv, AlgEquiv.trans_apply, associatedGradedCornerEquiv_apply,
    val_cornerAlgEquiv_apply, degreeAssociatedGradedEquiv_apply]

/-- The strand-algebra and fixed-content comparisons commute with compression. -/
@[simp]
theorem contentDegreeAssociatedGradedEquiv_compress (hP : P.IsFiltered)
    (z : QuiverHeckeAlgebra P.homogeneousPart n) :
    contentDegreeAssociatedGradedEquiv ν hP
        ((isIdempotentElem_contentIdempotent ν).compress z) =
      (isIdempotentElem_contentIdempotent ν).associatedGradedCompress
        (isMulCentral_contentIdempotent ν) (degreeFiltration P n)
        (one_mem_degreeFiltration_one P n) (toDegreeAssociatedGraded n hP z) := by
  rw [contentDegreeAssociatedGradedEquiv, AlgEquiv.trans_apply, cornerAlgEquiv_compress,
    associatedGradedCornerEquiv_compress, degreeAssociatedGradedEquiv_apply]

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
  rw [contentDegreeAssociatedGradedEquiv_apply,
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
  rw [contentDegreeAssociatedGradedEquiv_apply]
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
  (algEquivOfEmbedding (P := P.homogeneousPart)
    (P' := (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).homogeneousPart)
    (Function.Embedding.subtype (· ∈ ν.support))
    (fun i j ↦ by rw [Parameters.homogeneousPart_restrict, Parameters.Q_restrict])
    (by rw [← Finsupp.extendDomain_eq_embDomain_subtype,
      Finsupp.extendDomain_subtypeDomain ν fun _ h ↦ h])).trans
    (contentDegreeAssociatedGradedEquiv (ν.subtypeDomain (· ∈ ν.support))
      (hP.restrict (Function.Embedding.subtype (· ∈ ν.support))))

/-- The arbitrary-colour comparison sends a homogeneous normal form to the symbol, in its
coloured degree, of the same normal form for the filtered parameters. -/
@[simp]
theorem degreeAssociatedGradedEquiv_contentNormalForm (hP : P.IsFiltered)
    (τ : List (Fin (ν.degree - 1))) (a : Fin ν.degree →₀ ℕ)
    (i : {i : Fin ν.degree → ν.support // content i = ν.subtypeDomain (· ∈ ν.support)}) :
    degreeAssociatedGradedEquiv P ν hP (contentNormalForm _ τ a i) =
      totalSymbol
        (contentDegreeFiltration (P := P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
          (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support)))
        (one_mem_contentDegreeFiltration_one _)
        ((A.restrict (Function.Embedding.subtype (· ∈ ν.support))).wordDegree τ i.val +
          Finsupp.weight (fun r ↦ 2 * A.symmetrizer (i.val r)) a)
        (contentNormalForm _ τ a i) := by
  rw [degreeAssociatedGradedEquiv, AlgEquiv.trans_apply,
    algEquivOfEmbedding_contentNormalForm _ _ _ τ a i i rfl,
    contentDegreeAssociatedGradedEquiv_contentNormalForm]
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
    contentDegreeAssociatedGradedEquiv_mem_gradedPiece_iff,
    algEquivOfEmbedding_mem_contentGradedPiece_iff _ (fun _ _ ↦ by simp) (fun _ ↦ by simp)]

end ContentQuiverHeckeAlgebra

end TauCeti.KLR
