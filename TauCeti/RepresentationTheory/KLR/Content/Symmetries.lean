/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Symmetries.Grading
public import TauCeti.RepresentationTheory.KLR.Symmetries.Restrict
public import TauCeti.RingTheory.Idempotents.Corner.Opposite

/-!
# Diagram reflections of fixed-content quiver Hecke algebras

Horizontal reflection fixes sequence idempotents and reverses multiplication. Strand reversal
permutes the sequences of a given content and negates the reflected crossings. Both restrict to
each content block and preserve its degree pieces. These constructions apply to arbitrary
colour sets by taking the algebra on the finite support of the content.

The two reflections give the opposite-algebra identification for a block and identify the
graded dimensions of sequence corners with those of their strand-reversed corners, as used in
the passage from cyclotomic induction words to words in the positive half of the quantum group.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the diagrammatic symmetries.
-/

public section

open Sym (content content_comp_perm)

noncomputable section

open MulOpposite

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- Horizontal reflection fixes the content idempotent in the opposite algebra. -/
@[simp]
theorem reverseOpEquiv_contentIdempotent (ν : I →₀ ℕ) :
    reverseOpEquiv P n (contentIdempotent ν) = op (contentIdempotent ν) := by
  apply unop_injective
  simp [contentIdempotent_def, map_sum]

/-- Reversing all sequences preserves their content sum. -/
@[simp]
theorem strandRevEquiv_contentIdempotent (ν : I →₀ ℕ) :
    strandRevEquiv P n (contentIdempotent ν) = contentIdempotent ν := by
  rw [contentIdempotent_def, map_sum]
  simp only [strandRevEquiv_e]
  refine Finset.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl I)) (fun i => ?_)
    (fun _ _ => rfl)
  have hrev : (Equiv.arrowCongr Fin.revPerm (Equiv.refl I)) i = i ∘ Fin.rev := rfl
  have hcontent : content (i ∘ Fin.rev) = content i := content_comp_perm i Fin.revPerm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrev, hcontent]

/-- Horizontal reflection on a fixed-content corner, as an equivalence with its opposite. -/
def contentReverseOpEquiv (ν : I →₀ ℕ) :
    (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner ≃ₐ[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Cornerᵐᵒᵖ :=
  (isIdempotentElem_contentIdempotent ν).cornerAlgEquivToOpposite
    (reverseOpEquiv P n) (reverseOpEquiv_contentIdempotent ν)

/-- The underlying value of a reflected block element is its ambient reflection. -/
@[simp]
theorem val_unop_contentReverseOpEquiv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    (unop (contentReverseOpEquiv ν x)).val = unop (reverseOpEquiv P n x.val) :=
  IsIdempotentElem.val_unop_cornerAlgEquivToOpposite_apply _ _ _ x

/-- Reflecting a block element twice gives the original element. -/
@[simp]
theorem contentReverseOpEquiv_unop_contentReverseOpEquiv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    contentReverseOpEquiv ν (unop (contentReverseOpEquiv ν x)) = op x :=
  IsIdempotentElem.cornerAlgEquivToOpposite_unop_cornerAlgEquivToOpposite _ _ _
    reverseOpEquiv_unop_reverseOpEquiv x

/-- The inverse block reflection is horizontal reflection read in the opposite algebra. -/
@[simp]
theorem contentReverseOpEquiv_symm_apply (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Cornerᵐᵒᵖ) :
    (contentReverseOpEquiv ν).symm x = unop (contentReverseOpEquiv ν (unop x)) := by
  apply (contentReverseOpEquiv ν).symm_apply_eq.mpr
  rw [contentReverseOpEquiv_unop_contentReverseOpEquiv, op_unop]

/-- Compressing an ambient element to a block commutes with horizontal reflection. -/
@[simp]
theorem contentReverseOpEquiv_compress (ν : I →₀ ℕ) (x : QuiverHeckeAlgebra P n) :
    contentReverseOpEquiv ν ((isIdempotentElem_contentIdempotent ν).compress x) =
      op ((isIdempotentElem_contentIdempotent ν).compress (unop (reverseOpEquiv P n x))) :=
  IsIdempotentElem.cornerAlgEquivToOpposite_compress _ _ _ x

/-- Strand reversal on a fixed-content corner. -/
def contentStrandRevEquiv (ν : I →₀ ℕ) :
    (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner ≃ₐ[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  IsIdempotentElem.cornerAlgEquiv _ _ (strandRevEquiv P n) (strandRevEquiv_contentIdempotent ν)

/-- The underlying value of a strand-reversed block element is obtained by ambient reversal. -/
@[simp]
theorem val_contentStrandRevEquiv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    (contentStrandRevEquiv ν x).val = strandRevEquiv P n x.val :=
  IsIdempotentElem.val_cornerAlgEquiv_apply _ _ _ _ _

/-- Reversing strands twice gives the original block element. -/
@[simp]
theorem contentStrandRevEquiv_contentStrandRevEquiv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    contentStrandRevEquiv ν (contentStrandRevEquiv ν x) = x := by
  apply Subtype.ext
  simp

/-- The inverse fixed-content strand reversal is strand reversal itself. -/
@[simp]
theorem contentStrandRevEquiv_symm (ν : I →₀ ℕ) :
    (contentStrandRevEquiv (P := P) (n := n) ν).symm = contentStrandRevEquiv ν := by
  ext x
  exact (contentStrandRevEquiv ν).symm_apply_eq.mpr
    (contentStrandRevEquiv_contentStrandRevEquiv ν x).symm

/-- Compressing an ambient element to a block commutes with strand reversal. -/
@[simp]
theorem contentStrandRevEquiv_compress (ν : I →₀ ℕ) (x : QuiverHeckeAlgebra P n) :
    contentStrandRevEquiv ν ((isIdempotentElem_contentIdempotent ν).compress x) =
      (isIdempotentElem_contentIdempotent ν).compress (strandRevEquiv P n x) :=
  IsIdempotentElem.cornerAlgEquiv_compress _ _ _ _ _

/-- The two diagram reflections commute on a fixed-content block. -/
@[simp]
theorem contentReverseOpEquiv_contentStrandRevEquiv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    contentReverseOpEquiv ν (contentStrandRevEquiv ν x) =
      op (contentStrandRevEquiv ν (unop (contentReverseOpEquiv ν x))) := by
  apply unop_injective
  apply Subtype.ext
  simp

variable (P) in
/-- Strand reversal identifies the degree-`d` submodule of a sequence corner with the
corresponding submodule for the two reversed sequences. -/
def contentStrandRevCornerPieceEquiv (ν : I →₀ ℕ) (i j : Fin n → I) (d : ℤ) :
    ↥(contentGradedPiece P ν d ⊓ cornerSubmodule k
        ((isIdempotentElem_contentIdempotent ν).compress (e i))
        ((isIdempotentElem_contentIdempotent ν).compress (e j))) ≃ₗ[k]
      ↥(contentGradedPiece P ν d ⊓ cornerSubmodule k
        ((isIdempotentElem_contentIdempotent ν).compress (e (i ∘ Fin.rev)))
        ((isIdempotentElem_contentIdempotent ν).compress (e (j ∘ Fin.rev)))) := by
  refine (contentStrandRevEquiv ν).toLinearEquiv.ofSubmodules _ _ ?_
  ext x
  have he (l : Fin n → I) :
      IsIdempotentElem ((isIdempotentElem_contentIdempotent ν).compress (e (P := P) l)) := by
    simpa only [IsIdempotentElem.compressAlgHom_apply] using (isIdempotentElem_e P n l).map
      ((isIdempotentElem_contentIdempotent ν).compressAlgHom k (isMulCentral_contentIdempotent ν))
  simp only [Submodule.mem_map_equiv, Submodule.mem_inf, mem_cornerSubmodule_iff k (he _) (he _),
    ← AlgEquiv.toLinearEquiv_symm, contentStrandRevEquiv_symm, AlgEquiv.toLinearEquiv_apply,
    mem_contentGradedPiece_iff, val_contentStrandRevEquiv, strandRevEquiv_mem_gradedPiece_iff]
  apply and_congr_right
  intro _
  rw [← (contentStrandRevEquiv ν).injective.eq_iff]
  simp

/-- The degreewise equivalence of sequence corners acts by strand reversal. -/
@[simp]
theorem coe_contentStrandRevCornerPieceEquiv_apply (ν : I →₀ ℕ) (i j : Fin n → I) (d : ℤ)
    (x : ↥(contentGradedPiece P ν d ⊓ cornerSubmodule k
      ((isIdempotentElem_contentIdempotent ν).compress (e i))
      ((isIdempotentElem_contentIdempotent ν).compress (e j)))) :
    (contentStrandRevCornerPieceEquiv P ν i j d x :
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) =
      contentStrandRevEquiv ν x.val :=
  LinearEquiv.ofSubmodules_apply ..

/-- The inverse degreewise equivalence acts by reversing strands back. -/
@[simp]
theorem coe_contentStrandRevCornerPieceEquiv_symm_apply (ν : I →₀ ℕ) (i j : Fin n → I)
    (d : ℤ) (x : ↥(contentGradedPiece P ν d ⊓ cornerSubmodule k
      ((isIdempotentElem_contentIdempotent ν).compress (e (i ∘ Fin.rev)))
      ((isIdempotentElem_contentIdempotent ν).compress (e (j ∘ Fin.rev))))) :
    ((contentStrandRevCornerPieceEquiv P ν i j d).symm x :
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) =
      contentStrandRevEquiv ν x.val := by
  rw [contentStrandRevCornerPieceEquiv, LinearEquiv.ofSubmodules_symm_apply,
    ← AlgEquiv.toLinearEquiv_symm, contentStrandRevEquiv_symm, AlgEquiv.toLinearEquiv_apply]

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k] {A : SymmetrizableDatum I}
  (P : Parameters A k) (ν : I →₀ ℕ)

/-- Horizontal reflection of the fixed-content algebra for an arbitrary colour type. -/
def reverseOpEquiv :
    ContentQuiverHeckeAlgebra P ν ≃ₐ[k] (ContentQuiverHeckeAlgebra P ν)ᵐᵒᵖ :=
  contentReverseOpEquiv (ν.subtypeDomain (· ∈ ν.support))

/-- Horizontal reflection on the arbitrary-colour carrier uses the corner on the support. -/
theorem reverseOpEquiv_def :
    reverseOpEquiv P ν = contentReverseOpEquiv (ν.subtypeDomain (· ∈ ν.support)) := (rfl)

/-- Strand reversal of the fixed-content algebra for an arbitrary colour type. -/
def strandRevEquiv :
    ContentQuiverHeckeAlgebra P ν ≃ₐ[k] ContentQuiverHeckeAlgebra P ν :=
  contentStrandRevEquiv (ν.subtypeDomain (· ∈ ν.support))

/-- Strand reversal on the arbitrary-colour carrier uses the corner on the support. -/
theorem strandRevEquiv_def :
    strandRevEquiv P ν = contentStrandRevEquiv (ν.subtypeDomain (· ∈ ν.support)) := (rfl)

/-- Applying horizontal reflection twice is the identity. -/
@[simp]
theorem reverseOpEquiv_unop_reverseOpEquiv (x : ContentQuiverHeckeAlgebra P ν) :
    reverseOpEquiv P ν (unop (reverseOpEquiv P ν x)) = op x :=
  contentReverseOpEquiv_unop_contentReverseOpEquiv _ x

/-- The inverse of horizontal reflection acts by reflection in the opposite algebra. -/
@[simp]
theorem reverseOpEquiv_symm_apply (x : (ContentQuiverHeckeAlgebra P ν)ᵐᵒᵖ) :
    (reverseOpEquiv P ν).symm x = unop (reverseOpEquiv P ν (unop x)) :=
  contentReverseOpEquiv_symm_apply _ x

/-- Applying strand reversal twice is the identity. -/
@[simp]
theorem strandRevEquiv_strandRevEquiv (x : ContentQuiverHeckeAlgebra P ν) :
    strandRevEquiv P ν (strandRevEquiv P ν x) = x :=
  contentStrandRevEquiv_contentStrandRevEquiv _ x

/-- The inverse of strand reversal is strand reversal itself. -/
@[simp]
theorem strandRevEquiv_symm : (strandRevEquiv P ν).symm = strandRevEquiv P ν :=
  contentStrandRevEquiv_symm _

/-- Horizontal reflection commutes with compression from the algebra on the support. -/
@[simp]
theorem reverseOpEquiv_compress
    (x : QuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) ν.degree) :
    reverseOpEquiv P ν ((isIdempotentElem_contentIdempotent
      (ν.subtypeDomain (· ∈ ν.support))).compress x) =
      op ((isIdempotentElem_contentIdempotent (ν.subtypeDomain (· ∈ ν.support))).compress
        (unop (QuiverHeckeAlgebra.reverseOpEquiv _ _ x))) :=
  contentReverseOpEquiv_compress _ x

/-- Strand reversal commutes with compression from the algebra on the support. -/
@[simp]
theorem strandRevEquiv_compress
    (x : QuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) ν.degree) :
    strandRevEquiv P ν ((isIdempotentElem_contentIdempotent
      (ν.subtypeDomain (· ∈ ν.support))).compress x) =
      (isIdempotentElem_contentIdempotent (ν.subtypeDomain (· ∈ ν.support))).compress
        (QuiverHeckeAlgebra.strandRevEquiv _ _ x) :=
  contentStrandRevEquiv_compress _ x

/-- Horizontal reflection commutes with strand reversal on the arbitrary-colour block. -/
@[simp]
theorem reverseOpEquiv_strandRevEquiv (x : ContentQuiverHeckeAlgebra P ν) :
    reverseOpEquiv P ν (strandRevEquiv P ν x) =
      op (strandRevEquiv P ν (unop (reverseOpEquiv P ν x))) :=
  contentReverseOpEquiv_contentStrandRevEquiv _ x

/-- Horizontal reflection preserves and reflects word degree on the support of the content. -/
theorem unop_reverseOpEquiv_mem_contentGradedPiece_iff {d : ℤ}
    {x : ContentQuiverHeckeAlgebra P ν} :
    unop (reverseOpEquiv P ν x) ∈
      contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
        (ν.subtypeDomain (· ∈ ν.support)) d ↔
    x ∈ contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (ν.subtypeDomain (· ∈ ν.support)) d := by
  simp [reverseOpEquiv]

/-- Strand reversal preserves and reflects word degree on the support of the content. -/
theorem strandRevEquiv_mem_contentGradedPiece_iff {d : ℤ}
    {x : ContentQuiverHeckeAlgebra P ν} :
    strandRevEquiv P ν x ∈
      contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
        (ν.subtypeDomain (· ∈ ν.support)) d ↔
    x ∈ contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (ν.subtypeDomain (· ∈ ν.support)) d := by
  simp [strandRevEquiv]

variable {J : Type*} [Fintype J] [DecidableEq J] {A' : SymmetrizableDatum J}
  {P' : Parameters A' k} {μ : J →₀ ℕ} (f : J ↪ I)
  (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) (hμ : μ.embDomain f = ν)

/-- Realizing a block on any finite set of colours containing its support commutes with
horizontal reflection. -/
@[simp]
theorem algEquivOfEmbedding_unop_reverseOpEquiv (x : ContentQuiverHeckeAlgebra P ν) :
    algEquivOfEmbedding f hQ hμ (unop (reverseOpEquiv P ν x)) =
      unop (contentReverseOpEquiv μ (algEquivOfEmbedding f hQ hμ x)) := by
  apply (algEquivOfEmbedding f hQ hμ).symm.injective
  apply Subtype.ext
  simp only [AlgEquiv.symm_apply_apply, reverseOpEquiv, val_unop_contentReverseOpEquiv,
    val_algEquivOfEmbedding_symm_apply, restrictColors_unop_reverseOpEquiv]
  rw [← val_algEquivOfEmbedding_symm_apply f hQ hμ, AlgEquiv.symm_apply_apply]

/-- Realizing a block on any finite set of colours containing its support commutes with
strand reversal. -/
@[simp]
theorem algEquivOfEmbedding_strandRevEquiv (x : ContentQuiverHeckeAlgebra P ν) :
    algEquivOfEmbedding f hQ hμ (strandRevEquiv P ν x) =
      contentStrandRevEquiv μ (algEquivOfEmbedding f hQ hμ x) := by
  apply (algEquivOfEmbedding f hQ hμ).symm.injective
  apply Subtype.ext
  simp only [AlgEquiv.symm_apply_apply, strandRevEquiv, val_contentStrandRevEquiv,
    val_algEquivOfEmbedding_symm_apply, restrictColors_strandRevEquiv]
  rw [← val_algEquivOfEmbedding_symm_apply f hQ hμ, AlgEquiv.symm_apply_apply]

end TauCeti.KLR.ContentQuiverHeckeAlgebra
