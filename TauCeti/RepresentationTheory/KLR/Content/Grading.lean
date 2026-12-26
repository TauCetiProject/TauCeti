/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.RingTheory.Idempotents.Corner.Grading

/-!
# Grading the fixed-content quiver Hecke algebras

The content idempotent `e(ν)` is homogeneous of degree zero. Consequently the block
`R(ν) = e(ν) Rₙ e(ν)` inherits the integer grading of `Rₙ` for homogeneous parameters.
Compression to a block preserves degrees and is surjective in every degree. The product
decomposition of `Rₙ` into its content blocks restricts to a linear equivalence in each degree.

The pieces are defined for arbitrary parameters by intersecting the block with the ambient
coloured-word spans. Their multiplication and the degree formulas do not require homogeneity;
only the direct-sum decomposition into degrees requires homogeneous parameters.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the grading of `R(ν)`.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
-/

public section

open Sym (content)

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

/-- The central idempotent cutting out a content block has degree zero. -/
theorem contentIdempotent_mem_gradedPiece (ν : I →₀ ℕ) :
    contentIdempotent (P := P) (n := n) ν ∈ gradedPiece P n 0 := by
  rw [contentIdempotent_def]
  exact sum_mem fun i _ => e_mem_gradedPiece P i

/-- The degree-`d` piece of the fixed-content algebra `R(ν)`. -/
def contentGradedPiece (ν : I →₀ ℕ) (d : ℤ) :
    Submodule k (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  (isIdempotentElem_contentIdempotent ν).grading (gradedPiece P n) d

/-- Membership in a homogeneous piece of a content block is ambient membership. -/
@[simp]
theorem mem_contentGradedPiece_iff (ν : I →₀ ℕ) (d : ℤ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    x ∈ contentGradedPiece P ν d ↔ x.val ∈ gradedPiece P n d :=
  IsIdempotentElem.mem_grading_iff _ _ _ _

/-- The pieces of a content block multiply with addition of degrees. -/
instance (ν : I →₀ ℕ) : SetLike.GradedMonoid (contentGradedPiece P (n := n) ν) :=
  (isIdempotentElem_contentIdempotent ν).gradedMonoid
    (gradedPiece P n) (contentIdempotent_mem_gradedPiece P ν)

/-- Compressing an ambient homogeneous element gives a homogeneous element of the same degree
in the content block. -/
theorem compress_mem_contentGradedPiece (ν : I →₀ ℕ) {d : ℤ}
    {x : QuiverHeckeAlgebra P n} (hx : x ∈ gradedPiece P n d) :
    (isIdempotentElem_contentIdempotent ν).compress x ∈ contentGradedPiece P ν d :=
  IsIdempotentElem.compress_mem_grading _ _ (contentIdempotent_mem_gradedPiece P ν) hx

/-- Sequence idempotents have degree zero in every content block, vanishing off their content. -/
theorem compress_e_mem_contentGradedPiece (ν : I →₀ ℕ) (i : Fin n → I) :
    (isIdempotentElem_contentIdempotent ν).compress (e i) ∈ contentGradedPiece P ν 0 :=
  compress_mem_contentGradedPiece P ν (e_mem_gradedPiece P i)

/-- Coloured dots in a content block have degree `2d_(iᵣ)`. -/
theorem compress_y_mul_e_mem_contentGradedPiece (ν : I →₀ ℕ) (r : Fin n) (i : Fin n → I) :
    (isIdempotentElem_contentIdempotent ν).compress (y r * e i) ∈
      contentGradedPiece P ν (2 * A.symmetrizer (i r)) :=
  compress_mem_contentGradedPiece P ν (y_mul_e_mem_gradedPiece P r i)

/-- Coloured crossings in a content block have their Cartan crossing degree. -/
theorem compress_psi_mul_e_mem_contentGradedPiece (ν : I →₀ ℕ) (r : Fin (n - 1))
    (i : Fin n → I) :
    (isIdempotentElem_contentIdempotent ν).compress (psi r * e i) ∈
      contentGradedPiece P ν (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) :=
  compress_mem_contentGradedPiece P ν (psi_mul_e_mem_gradedPiece P r i)

/-- Each content block is internally graded for homogeneous parameters. -/
theorem isInternal_contentGradedPiece (hP : P.IsHomogeneous) (ν : I →₀ ℕ) :
    DirectSum.IsInternal (contentGradedPiece P (n := n) ν) := by
  let : Fact P.IsHomogeneous := ⟨hP⟩
  exact IsIdempotentElem.isInternal_grading _ _ (contentIdempotent_mem_gradedPiece P ν)

/-- The integer grading on `R(ν)` for homogeneous parameters. -/
instance [Fact P.IsHomogeneous] (ν : I →₀ ℕ) :
    GradedAlgebra (contentGradedPiece P (n := n) ν) :=
  (isInternal_contentGradedPiece P Fact.out ν).gradedAlgebra

/-- The homogeneous components in a content block are the ambient homogeneous components. -/
@[simp]
theorem val_decompose_contentGradedPiece [Fact P.IsHomogeneous] (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) (d : ℤ) :
    (DirectSum.decompose (contentGradedPiece P ν) x d :
      (isIdempotentElem_contentIdempotent ν).Corner).val =
      (DirectSum.decompose (gradedPiece P n) x.val d : QuiverHeckeAlgebra P n) := by
  let : GradedAlgebra ((isIdempotentElem_contentIdempotent (P := P) ν).grading
      (gradedPiece P n)) := inferInstanceAs (GradedAlgebra (contentGradedPiece P ν))
  exact IsIdempotentElem.val_decompose_grading _ _ _ _

/-- Projection from `Rₙ` onto `R(ν)` as a graded algebra map. -/
def contentProjection [Fact P.IsHomogeneous] (ν : I →₀ ℕ) :
    gradedPiece P n →ₐᵍ[k] contentGradedPiece P (n := n) ν := by
  letI : GradedAlgebra ((isIdempotentElem_contentIdempotent (P := P) ν).grading
      (gradedPiece P n)) := inferInstanceAs (GradedAlgebra (contentGradedPiece P ν))
  exact (isIdempotentElem_contentIdempotent ν).compressGradedAlgHom
    (gradedPiece P n) (contentIdempotent_mem_gradedPiece P ν) (isMulCentral_contentIdempotent ν)

/-- The underlying algebra map of content projection is central compression. -/
@[simp]
theorem contentProjection_toAlgHom [Fact P.IsHomogeneous] (ν : I →₀ ℕ) :
    (contentProjection P (n := n) ν).toAlgHom =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) := by
  simp only [contentProjection, IsIdempotentElem.compressGradedAlgHom_toAlgHom]

/-- The ambient value of content projection is multiplication by the content idempotent. -/
@[simp]
theorem val_contentProjection [Fact P.IsHomogeneous] (ν : I →₀ ℕ)
    (x : QuiverHeckeAlgebra P n) :
    (contentProjection P ν x).val = contentIdempotent ν * x := by
  rw [← GradedAlgHom.coe_toAlgHom, contentProjection_toAlgHom]
  exact IsIdempotentElem.val_compressAlgHom _ _ _ _

/-- A content projection is surjective in each degree. -/
theorem contentProjection_surjective_on_piece [Fact P.IsHomogeneous] (ν : I →₀ ℕ) (d : ℤ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner)
    (hx : x ∈ contentGradedPiece P ν d) :
    ∃ y ∈ gradedPiece P n d, contentProjection P ν y = x := by
  let : GradedAlgebra ((isIdempotentElem_contentIdempotent (P := P) ν).grading
      (gradedPiece P n)) := inferInstanceAs (GradedAlgebra (contentGradedPiece P ν))
  obtain ⟨y, hy, hyx⟩ :=
    IsIdempotentElem.surjective_compressGradedAlgHom_on_piece _ _
      (contentIdempotent_mem_gradedPiece P ν) (isMulCentral_contentIdempotent ν) d x hx
  refine ⟨y, hy, ?_⟩
  rw [← GradedAlgHom.coe_toAlgHom, contentProjection_toAlgHom]
  rw [← GradedAlgHom.coe_toAlgHom, IsIdempotentElem.compressGradedAlgHom_toAlgHom] at hyx
  exact hyx

/-- For homogeneous parameters, each homogeneous piece of a fixed-content algebra `R(ν)` is the
image of the piece of the same degree of the quiver Hecke algebra under the content projection. -/
theorem contentGradedPiece_eq_map [Fact P.IsHomogeneous] (ν : I →₀ ℕ) (d : ℤ) :
    contentGradedPiece P (n := n) ν d =
      (gradedPiece P n d).map (contentProjection P ν).toLinearMap := by
  refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.mpr fun y hy => ?_)
  · obtain ⟨y, hy, rfl⟩ := contentProjection_surjective_on_piece P ν d x hx
    exact ⟨y, hy, rfl⟩
  · exact (contentProjection P ν).map_mem hy

/-- An element is homogeneous of degree `d` exactly when all of its content components are. -/
theorem mem_gradedPiece_iff_contentAlgEquiv (d : ℤ) (x : QuiverHeckeAlgebra P n) :
    x ∈ gradedPiece P n d ↔
      ∀ ν : Finset.univ.image (content (I := I) (n := n)),
        contentAlgEquiv P n x ν ∈ contentGradedPiece P ν.val d := by
  constructor
  · intro hx ν
    rw [mem_contentGradedPiece_iff, val_contentAlgEquiv_apply]
    simpa using SetLike.mul_mem_graded (contentIdempotent_mem_gradedPiece P ν.val) hx
  · intro hx
    rw [← (contentAlgEquiv P n).symm_apply_apply x, contentAlgEquiv_symm_apply]
    exact sum_mem fun ν _ => (mem_contentGradedPiece_iff P ν.val d _).mp (hx ν)

/-- The content product decomposition restricted to any homogeneous piece. -/
def contentPieceEquiv (d : ℤ) :
    gradedPiece P n d ≃ₗ[k]
      ∀ ν : Finset.univ.image (content (I := I) (n := n)),
        contentGradedPiece P (n := n) ν.val d where
  toFun x ν := ⟨contentAlgEquiv P n x.val ν,
    (mem_gradedPiece_iff_contentAlgEquiv P d x.val).mp x.property ν⟩
  invFun z := ⟨(contentAlgEquiv P n).symm (fun ν => (z ν).val),
    (mem_gradedPiece_iff_contentAlgEquiv P d _).mpr (by
      rw [(contentAlgEquiv P n).apply_symm_apply]
      exact fun ν => (z ν).property)⟩
  left_inv x := Subtype.ext ((contentAlgEquiv P n).symm_apply_apply x.val)
  right_inv z := by
    funext ν
    exact Subtype.ext (congrFun ((contentAlgEquiv P n).apply_symm_apply (fun ν => (z ν).val)) ν)
  map_add' _ _ := by ext ν; exact congrFun (map_add (contentAlgEquiv P n) _ _) ν
  map_smul' _ _ := by ext ν; exact congrFun ((contentAlgEquiv P n).toLinearEquiv.map_smul _ _) ν

@[simp]
theorem contentPieceEquiv_apply (d : ℤ) (x : gradedPiece P n d)
    (ν : Finset.univ.image (content (I := I) (n := n))) :
    (contentPieceEquiv P d x ν).val = contentAlgEquiv P n x.val ν := (rfl)

/-- Reassembling a family of homogeneous content components sums their ambient values. -/
@[simp]
theorem contentPieceEquiv_symm_apply (d : ℤ)
    (z : ∀ ν : Finset.univ.image (content (I := I) (n := n)),
      contentGradedPiece P (n := n) ν.val d) :
    ((contentPieceEquiv P d).symm z).val = ∑ ν, (z ν).val.val :=
  contentAlgEquiv_symm_apply _

end TauCeti.KLR.QuiverHeckeAlgebra
