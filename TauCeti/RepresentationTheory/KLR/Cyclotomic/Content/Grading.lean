/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Concatenation
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Grading
public import TauCeti.RepresentationTheory.KLR.Content.Grading

/-!
# Graded fixed-content cyclotomic scalar maps

The content projection and the two-block projection `e(β,ν)` have degree zero in the
cyclotomic quotient. Their corner algebras therefore inherit the ambient grading. The scalar
map from `R^Λ(β)` to the corner at `e(β,ν)` preserves this grading: placing the initial block
preserves degree, and the final-block content projection has degree zero.

For a one-strand final block this is the graded scalar map used by cyclotomic induction and
restriction. No shift is built into the map; shifts of the resulting modules can be chosen
independently. Neither projection is required to be nonzero.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §§4 and 6.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n m : ℕ}

/-- A content projection has degree zero in the cyclotomic quotient. -/
theorem mkAlgHom_contentIdempotent_mem_gradedPiece (ν : I →₀ ℕ) :
    mkAlgHom (Λ := Λ) (contentIdempotent (P := P) (n := n) ν) ∈ gradedPiece P n Λ 0 :=
  mkAlgHom_mem_gradedPiece (contentIdempotent_mem_gradedPiece P ν)

/-- The grading of the fixed-content cyclotomic algebra `R^Λ(ν)`. -/
def contentGradedPiece (ν : I →₀ ℕ) (d : ℤ) :
    Submodule k (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent ν).grading (gradedPiece P n Λ) d

/-- The fixed-content pieces are the grading inherited from the ambient algebra. -/
theorem contentGradedPiece_def (ν : I →₀ ℕ) :
    contentGradedPiece P Λ (n := n) ν =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).grading (gradedPiece P n Λ) := (rfl)

/-- Homogeneity in a fixed-content corner is homogeneity of its ambient value. -/
@[simp]
theorem mem_contentGradedPiece_iff (ν : I →₀ ℕ) (d : ℤ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).Corner) :
    x ∈ contentGradedPiece P Λ ν d ↔ x.val ∈ gradedPiece P n Λ d :=
  IsIdempotentElem.mem_grading_iff _ _ _ _

/-- Multiplication of homogeneous fixed-content cyclotomic elements adds degrees. -/
instance (ν : I →₀ ℕ) : SetLike.GradedMonoid (contentGradedPiece P Λ (n := n) ν) :=
  (isIdempotentElem_mkAlgHom_contentIdempotent ν).gradedMonoid
    (gradedPiece P n Λ) (mkAlgHom_contentIdempotent_mem_gradedPiece P Λ ν)

/-- Fixed-content cyclotomic algebras are graded for homogeneous parameters. -/
instance [Fact P.IsHomogeneous] (ν : I →₀ ℕ) :
    GradedAlgebra (contentGradedPiece P Λ (n := n) ν) := by
  apply DirectSum.IsInternal.gradedAlgebra
  rw [contentGradedPiece_def]
  exact
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).isInternal_grading
      (gradedPiece P n Λ) (mkAlgHom_contentIdempotent_mem_gradedPiece P Λ ν)

/-- Homogeneous components in a cyclotomic content block are the ambient components. -/
@[simp]
theorem val_decompose_contentGradedPiece [Fact P.IsHomogeneous] (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).Corner) (d : ℤ) :
    (DirectSum.decompose (contentGradedPiece P Λ ν) x d :
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).Corner).val =
      (DirectSum.decompose (gradedPiece P n Λ) x.val d :
        CyclotomicQuiverHeckeAlgebra P n Λ) := by
  let : GradedAlgebra ((isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).grading (gradedPiece P n Λ)) :=
    inferInstanceAs (GradedAlgebra (contentGradedPiece P Λ ν))
  exact IsIdempotentElem.val_decompose_grading _ _ _ _

/-- The fixed-content quotient map preserves each homogeneous piece for all parameters. -/
theorem contentMkAlgHom_mem_contentGradedPiece (ν : I →₀ ℕ) {d : ℤ}
    {x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner}
    (hx : x ∈ QuiverHeckeAlgebra.contentGradedPiece P ν d) :
    contentMkAlgHom (Λ := Λ) ν x ∈ contentGradedPiece P Λ ν d := by
  rw [mem_contentGradedPiece_iff, val_contentMkAlgHom_apply]
  exact mkAlgHom_mem_gradedPiece ((QuiverHeckeAlgebra.mem_contentGradedPiece_iff P ν d x).mp hx)

/-- The degree-`d` piece of `R^Λ(ν)` is the image of the degree-`d` piece of `R(ν)`. -/
theorem contentGradedPiece_eq_map (ν : I →₀ ℕ) (d : ℤ) :
    contentGradedPiece P Λ (n := n) ν d =
      (QuiverHeckeAlgebra.contentGradedPiece P ν d).map (contentMkAlgHom ν).toLinearMap := by
  have hf : contentMkAlgHom (P := P) (n := n) (Λ := Λ) ν =
      (isIdempotentElem_contentIdempotent ν).cornerAlgHom
        (isIdempotentElem_mkAlgHom_contentIdempotent ν) mkAlgHom rfl := by
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    exact (val_contentMkAlgHom_apply ν x).trans
      (IsIdempotentElem.val_cornerAlgHom_apply _ _ _ _ x).symm
  rw [hf]
  ext x
  have h := congrArg (fun M => x ∈ M)
    ((isIdempotentElem_contentIdempotent ν).grading_map
      (QuiverHeckeAlgebra.gradedPiece P n) (contentIdempotent_mem_gradedPiece P ν) mkAlgHom d)
  simpa only [mem_contentGradedPiece_iff, QuiverHeckeAlgebra.mem_contentGradedPiece_iff,
    IsIdempotentElem.mem_grading_iff, mem_gradedPiece_iff, Submodule.mem_map,
    AlgHom.toLinearMap_apply, Subtype.ext_iff, val_contentMkAlgHom_apply,
    IsIdempotentElem.val_cornerAlgHom_apply] using (iff_of_eq h)

/-- The quotient from a fixed-content quiver Hecke algebra to its cyclotomic quotient is graded. -/
def contentMkGradedAlgHom [Fact P.IsHomogeneous] (ν : I →₀ ℕ) :
    QuiverHeckeAlgebra.contentGradedPiece P (n := n) ν →ₐᵍ[k]
      contentGradedPiece P Λ (n := n) ν where
  __ := contentMkAlgHom ν
  map_mem := contentMkAlgHom_mem_contentGradedPiece P Λ ν

@[simp]
theorem contentMkGradedAlgHom_toAlgHom [Fact P.IsHomogeneous] (ν : I →₀ ℕ) :
    (contentMkGradedAlgHom P Λ (n := n) ν).toAlgHom = contentMkAlgHom ν := (rfl)

/-- On ambient values the graded content quotient map is the cyclotomic quotient map. -/
@[simp]
theorem val_contentMkGradedAlgHom_apply [Fact P.IsHomogeneous] (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    (contentMkGradedAlgHom P Λ ν x).val = mkAlgHom x.val :=
  val_contentMkAlgHom_apply ν x

/-- Projection onto a fixed-content cyclotomic block preserves degrees. -/
def contentProjection [Fact P.IsHomogeneous] (ν : I →₀ ℕ) :
    gradedPiece P n Λ →ₐᵍ[k] contentGradedPiece P Λ (n := n) ν := by
  letI : GradedAlgebra ((isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) ν).grading (gradedPiece P n Λ)) :=
    inferInstanceAs (GradedAlgebra (contentGradedPiece P Λ ν))
  exact (isIdempotentElem_mkAlgHom_contentIdempotent ν).compressGradedAlgHom
    (gradedPiece P n Λ) (mkAlgHom_contentIdempotent_mem_gradedPiece P Λ ν)
    (isMulCentral_mkAlgHom_contentIdempotent ν)

@[simp]
theorem contentProjection_toAlgHom [Fact P.IsHomogeneous] (ν : I →₀ ℕ) :
    (contentProjection P Λ (n := n) ν).toAlgHom =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent ν) := by
  simp only [contentProjection, IsIdempotentElem.compressGradedAlgHom_toAlgHom]

/-- The ambient value of projection onto a content block is multiplication by its idempotent. -/
@[simp]
theorem val_contentProjection [Fact P.IsHomogeneous] (ν : I →₀ ℕ)
    (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    (contentProjection P Λ ν x).val = mkAlgHom (contentIdempotent ν) * x := by
  rw [← GradedAlgHom.coe_toAlgHom, contentProjection_toAlgHom]
  exact IsIdempotentElem.val_compressAlgHom _ _ _ _

/-- The two-block projection for cyclotomic induction and restriction has degree zero. -/
theorem concatIdempotent_mem_gradedPiece (β ν : I →₀ ℕ) :
    concatIdempotent P Λ n m β ν ∈ gradedPiece P (n + m) Λ 0 := by
  rw [concatIdempotent_eq_sum]
  exact sum_mem fun i _ => sum_mem fun j _ => mkAlgHom_e_mem_gradedPiece (Fin.append i j)

/-- The grading on the cyclotomic two-block corner at `e(β,ν)`. -/
def concatGradedPiece (β ν : I →₀ ℕ) (d : ℤ) :
    Submodule k (isIdempotentElem_concatIdempotent P Λ n m β ν).Corner :=
  (isIdempotentElem_concatIdempotent P Λ n m β ν).grading (gradedPiece P (n + m) Λ) d

/-- The two-block pieces are the grading inherited from the ambient algebra. -/
theorem concatGradedPiece_def (β ν : I →₀ ℕ) :
    concatGradedPiece P Λ (n := n) (m := m) β ν =
      (isIdempotentElem_concatIdempotent P Λ n m β ν).grading (gradedPiece P (n + m) Λ) := (rfl)

/-- Homogeneity in the two-block corner is homogeneity of the ambient element. -/
@[simp]
theorem mem_concatGradedPiece_iff (β ν : I →₀ ℕ) (d : ℤ)
    (x : (isIdempotentElem_concatIdempotent P Λ n m β ν).Corner) :
    x ∈ concatGradedPiece P Λ β ν d ↔ x.val ∈ gradedPiece P (n + m) Λ d :=
  IsIdempotentElem.mem_grading_iff _ _ _ _

/-- The two-block corner pieces multiply with addition of degrees. -/
instance (β ν : I →₀ ℕ) : SetLike.GradedMonoid (concatGradedPiece P Λ (n := n) (m := m) β ν) :=
  (isIdempotentElem_concatIdempotent P Λ n m β ν).gradedMonoid
    (gradedPiece P (n + m) Λ) (concatIdempotent_mem_gradedPiece P Λ β ν)

/-- The cyclotomic two-block corner inherits the ambient grading. -/
instance [Fact P.IsHomogeneous] (β ν : I →₀ ℕ) :
    GradedAlgebra (concatGradedPiece P Λ (n := n) (m := m) β ν) := by
  apply DirectSum.IsInternal.gradedAlgebra
  rw [concatGradedPiece_def]
  exact
    (isIdempotentElem_concatIdempotent P Λ n m β ν).isInternal_grading
      (gradedPiece P (n + m) Λ) (concatIdempotent_mem_gradedPiece P Λ β ν)

/-- Homogeneous components in a cyclotomic two-block corner are the ambient components. -/
@[simp]
theorem val_decompose_concatGradedPiece [Fact P.IsHomogeneous] (β ν : I →₀ ℕ)
    (x : (isIdempotentElem_concatIdempotent P Λ n m β ν).Corner) (d : ℤ) :
    (DirectSum.decompose (concatGradedPiece P Λ β ν) x d :
      (isIdempotentElem_concatIdempotent P Λ n m β ν).Corner).val =
      (DirectSum.decompose (gradedPiece P (n + m) Λ) x.val d :
        CyclotomicQuiverHeckeAlgebra P (n + m) Λ) := by
  let : GradedAlgebra ((isIdempotentElem_concatIdempotent P Λ n m β ν).grading
      (gradedPiece P (n + m) Λ)) :=
    inferInstanceAs (GradedAlgebra (concatGradedPiece P Λ β ν))
  exact IsIdempotentElem.val_decompose_grading _ _ _ _

/-- The fixed-content scalar map for cyclotomic induction and restriction preserves degrees. -/
theorem contentInitialBlockMap_mem_concatGradedPiece (β ν : I →₀ ℕ) {d : ℤ}
    {x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) β).Corner}
    (hx : x ∈ contentGradedPiece P Λ β d) :
    contentInitialBlockMap P Λ n m β ν x ∈ concatGradedPiece P Λ β ν d := by
  rw [mem_concatGradedPiece_iff, val_contentInitialBlockMap_apply]
  simpa only [add_zero] using SetLike.mul_mem_graded
    (initialBlockMap_mem_gradedPiece (by omega) ((mem_contentGradedPiece_iff P Λ β d x).mp hx))
    (mkAlgHom_mem_gradedPiece
      (blockMap_mem_gradedPiece le_rfl (contentIdempotent_mem_gradedPiece P ν)))

/-- The graded scalar map `R^Λ(β) → e(β,ν)R^Λ(β+ν)e(β,ν)`. -/
def contentInitialBlockMapGraded [Fact P.IsHomogeneous] (β ν : I →₀ ℕ) :
    contentGradedPiece P Λ (n := n) β →ₐᵍ[k] concatGradedPiece P Λ (n := n) (m := m) β ν where
  __ := contentInitialBlockMap P Λ n m β ν
  map_mem := contentInitialBlockMap_mem_concatGradedPiece P Λ β ν

@[simp]
theorem contentInitialBlockMapGraded_toAlgHom [Fact P.IsHomogeneous] (β ν : I →₀ ℕ) :
    (contentInitialBlockMapGraded P Λ (n := n) (m := m) β ν).toAlgHom =
      contentInitialBlockMap P Λ n m β ν := (rfl)

/-- On ambient values the graded scalar map places the initial block and projects to the
prescribed final content. -/
@[simp]
theorem val_contentInitialBlockMapGraded_apply [Fact P.IsHomogeneous] (β ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) β).Corner) :
    (contentInitialBlockMapGraded P Λ (m := m) β ν x).val =
      initialBlockMap P Λ n (n + m) (by omega) x.val *
        mkAlgHom (blockMap P n m (n + m) le_rfl (contentIdempotent ν)) :=
  val_contentInitialBlockMap_apply P Λ n m β ν x

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
