/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Symmetries
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Symmetries.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Symmetries.Restrict

/-!
# Horizontal reflection of fixed-content cyclotomic quotients

Horizontal diagram reflection on a quiver Hecke algebra descends to the cyclotomic quotient
and fixes the content idempotents. Its restriction to each block is a degree-preserving
anti-involution. This identifies the opposite algebra of a cyclotomic block, as needed to
transport left and right module constructions.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients and their anti-involution.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

/-- Horizontal reflection on a cyclotomic content block, as an equivalence with its opposite. -/
def contentReverseOpEquiv (ν : I →₀ ℕ) :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner ≃ₐ[k]
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Cornerᵐᵒᵖ :=
  (isIdempotentElem_mkAlgHom_contentIdempotent ν).cornerAlgEquivToOpposite
    (reverseOpEquiv P n Λ) (by simp [reverseOpEquiv_mkAlgHom])

/-- The underlying value of a reflected block element is its ambient cyclotomic reflection. -/
@[simp]
theorem val_unop_contentReverseOpEquiv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner) :
    (unop (contentReverseOpEquiv ν x)).val = unop (reverseOpEquiv P n Λ x.val) :=
  IsIdempotentElem.val_unop_cornerAlgEquivToOpposite_apply _ _ _ x

/-- Reflecting a cyclotomic block element twice gives the original element. -/
@[simp]
theorem contentReverseOpEquiv_unop_contentReverseOpEquiv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner) :
    contentReverseOpEquiv ν (unop (contentReverseOpEquiv ν x)) = op x :=
  IsIdempotentElem.cornerAlgEquivToOpposite_unop_cornerAlgEquivToOpposite _ _ _
    reverseOpEquiv_unop_reverseOpEquiv x

/-- The inverse cyclotomic block reflection acts by reflection in the opposite algebra. -/
@[simp]
theorem contentReverseOpEquiv_symm_apply (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Cornerᵐᵒᵖ) :
    (contentReverseOpEquiv ν).symm x = unop (contentReverseOpEquiv ν (unop x)) := by
  apply (contentReverseOpEquiv ν).symm_apply_eq.mpr
  rw [contentReverseOpEquiv_unop_contentReverseOpEquiv, op_unop]

/-- Compressing an ambient cyclotomic element to a block commutes with horizontal reflection. -/
@[simp]
theorem contentReverseOpEquiv_compress (ν : I →₀ ℕ) (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    contentReverseOpEquiv ν ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compress x) =
      op ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
        (unop (reverseOpEquiv P n Λ x))) :=
  IsIdempotentElem.cornerAlgEquivToOpposite_compress _ _ _ x

/-- The horizontal reflection of a cyclotomic block preserves and reflects each degree piece. -/
theorem unop_contentReverseOpEquiv_mem_contentGradedPiece_iff (ν : I →₀ ℕ) {d : ℤ}
    {x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner} :
    unop (contentReverseOpEquiv ν x) ∈ contentGradedPiece P Λ ν d ↔
      x ∈ contentGradedPiece P Λ ν d := by
  simp only [mem_contentGradedPiece_iff, val_unop_contentReverseOpEquiv,
    unop_reverseOpEquiv_mem_gradedPiece_iff]

/-- The fixed-content cyclotomic quotient map commutes with horizontal reflection. -/
@[simp]
theorem contentMkAlgHom_unop_contentReverseOpEquiv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    contentMkAlgHom (Λ := Λ) ν (unop (QuiverHeckeAlgebra.contentReverseOpEquiv ν x)) =
      unop (contentReverseOpEquiv ν (contentMkAlgHom ν x)) := by
  apply Subtype.ext
  simp [reverseOpEquiv_mkAlgHom]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

namespace TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra

open CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k] {A : SymmetrizableDatum I}
  (P : Parameters A k) (Λ : I → ℕ) (ν : I →₀ ℕ)

/-- Horizontal reflection of the fixed-content cyclotomic quotient for an arbitrary colour type. -/
def reverseOpEquiv :
    ContentCyclotomicQuiverHeckeAlgebra P Λ ν ≃ₐ[k]
      (ContentCyclotomicQuiverHeckeAlgebra P Λ ν)ᵐᵒᵖ :=
  contentReverseOpEquiv (ν.subtypeDomain (· ∈ ν.support))

/-- Cyclotomic horizontal reflection on the arbitrary-colour carrier uses the corner on the
support. -/
theorem reverseOpEquiv_def :
    reverseOpEquiv P Λ ν = contentReverseOpEquiv (ν.subtypeDomain (· ∈ ν.support)) := (rfl)

/-- Applying cyclotomic horizontal reflection twice is the identity. -/
@[simp]
theorem reverseOpEquiv_unop_reverseOpEquiv (x : ContentCyclotomicQuiverHeckeAlgebra P Λ ν) :
    reverseOpEquiv P Λ ν (unop (reverseOpEquiv P Λ ν x)) = op x :=
  contentReverseOpEquiv_unop_contentReverseOpEquiv _ x

/-- The inverse cyclotomic reflection acts by reflection in the opposite algebra. -/
@[simp]
theorem reverseOpEquiv_symm_apply (x : (ContentCyclotomicQuiverHeckeAlgebra P Λ ν)ᵐᵒᵖ) :
    (reverseOpEquiv P Λ ν).symm x = unop (reverseOpEquiv P Λ ν (unop x)) :=
  contentReverseOpEquiv_symm_apply _ x

/-- Cyclotomic horizontal reflection commutes with compression from the quotient on the support. -/
@[simp]
theorem reverseOpEquiv_compress
    (x : CyclotomicQuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      ν.degree (fun c => Λ c.val)) :
    reverseOpEquiv P Λ ν ((isIdempotentElem_mkAlgHom_contentIdempotent
      (ν.subtypeDomain (· ∈ ν.support))).compress x) =
      op ((isIdempotentElem_mkAlgHom_contentIdempotent (ν.subtypeDomain (· ∈ ν.support))).compress
        (unop (CyclotomicQuiverHeckeAlgebra.reverseOpEquiv _ _ _ x))) :=
  contentReverseOpEquiv_compress _ x

/-- Cyclotomic horizontal reflection preserves and reflects word degree on the support of the
content. -/
theorem unop_reverseOpEquiv_mem_contentGradedPiece_iff {d : ℤ}
    {x : ContentCyclotomicQuiverHeckeAlgebra P Λ ν} :
    unop (reverseOpEquiv P Λ ν x) ∈
      contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
        (fun c => Λ c.val) (ν.subtypeDomain (· ∈ ν.support)) d ↔
    x ∈ contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (fun c => Λ c.val) (ν.subtypeDomain (· ∈ ν.support)) d :=
  unop_contentReverseOpEquiv_mem_contentGradedPiece_iff _

/-- The quotient on the finite support of a content intertwines its two horizontal reflections. -/
@[simp]
theorem contentMkAlgHom_unop_reverseOpEquiv (x : ContentQuiverHeckeAlgebra P ν) :
    contentMkAlgHom (Λ := fun c : ν.support => Λ c.val) (ν.subtypeDomain (· ∈ ν.support))
        (unop (ContentQuiverHeckeAlgebra.reverseOpEquiv P ν x)) =
      unop (reverseOpEquiv P Λ ν
        (contentMkAlgHom (ν.subtypeDomain (· ∈ ν.support)) x)) := by
  rw [ContentQuiverHeckeAlgebra.reverseOpEquiv_def, reverseOpEquiv_def]
  exact contentMkAlgHom_unop_contentReverseOpEquiv _ x

variable {J : Type*} [Fintype J] [DecidableEq J] {A' : SymmetrizableDatum J}
  {P' : Parameters A' k} {Λ' : J → ℕ} {μ : J →₀ ℕ} (f : J ↪ I)
  (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) (hΛ : ∀ c, Λ (f c) = Λ' c)
  (hμ : μ.embDomain f = ν)

/-- Realizing a cyclotomic block on any finite set of colours containing its support commutes
with horizontal reflection. -/
@[simp]
theorem algEquivOfEmbedding_unop_reverseOpEquiv
    (x : ContentCyclotomicQuiverHeckeAlgebra P Λ ν) :
    algEquivOfEmbedding f hQ hΛ hμ (unop (reverseOpEquiv P Λ ν x)) =
      unop (contentReverseOpEquiv μ (algEquivOfEmbedding f hQ hΛ hμ x)) := by
  apply (algEquivOfEmbedding f hQ hΛ hμ).symm.injective
  apply Subtype.ext
  simp only [AlgEquiv.symm_apply_apply, reverseOpEquiv, val_unop_contentReverseOpEquiv,
    val_algEquivOfEmbedding_symm_apply, restrictColors_unop_reverseOpEquiv]
  rw [← val_algEquivOfEmbedding_symm_apply f hQ hΛ hμ, AlgEquiv.symm_apply_apply]

end TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra
