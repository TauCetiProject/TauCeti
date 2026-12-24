/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Rescale.Grading

/-!
# Rescaling fixed-content cyclotomic quiver Hecke algebras

Rescaling commutes with restricting the parameters to the finite support of a content.
Consequently Rouquier's change of normalization on the dots and crossings induces an algebra
isomorphism on the cyclotomic block for arbitrary colour types. It preserves and reflects
the word-degree pieces, giving a degree-preserving isomorphism for homogeneous parameters.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [CommRing k] [Fintype I] [DecidableEq I] {A : SymmetrizableDatum I}
  {P P' : Parameters A k} {n : ℕ} {Λ : I → ℕ} {μ : I → kˣ} {κ : ∀ i j : I, i ≠ j → kˣ}
  (hP : P.rescale μ κ = P')

/-- Rescaling fixes the content projector in the quotient, because it fixes every sequence
idempotent. -/
theorem rescaleAlgEquiv_mkAlgHom_contentIdempotent (ν : I →₀ ℕ) :
    rescaleAlgEquiv (Λ := Λ) hP (mkAlgHom (contentIdempotent (n := n) ν)) =
      mkAlgHom (contentIdempotent ν) := by
  simp only [rescaleAlgEquiv_mkAlgHom, contentIdempotent_def, map_sum, rescaleAlgHom_e]

/-- Rescaling the generators of the cyclotomic block of content `ν`. -/
def contentRescaleAlgEquiv (ν : I →₀ ℕ) :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner ≃ₐ[k]
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent ν).cornerAlgEquiv
    (isIdempotentElem_mkAlgHom_contentIdempotent ν) (rescaleAlgEquiv hP)
    (rescaleAlgEquiv_mkAlgHom_contentIdempotent hP ν)

/-- The rescaling of a block is the ambient cyclotomic rescaling on its underlying elements. -/
@[simp]
theorem val_contentRescaleAlgEquiv_apply (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner) :
    (contentRescaleAlgEquiv hP ν x).val = rescaleAlgEquiv hP x.val :=
  IsIdempotentElem.val_cornerAlgEquiv_apply ..

/-- Rescaling a compressed representative is compression of the rescaled representative. -/
@[simp]
theorem contentRescaleAlgEquiv_compress_mkAlgHom (ν : I →₀ ℕ) (x : QuiverHeckeAlgebra P' n) :
    contentRescaleAlgEquiv (Λ := Λ) hP ν
        ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compress (mkAlgHom x)) =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
        (mkAlgHom (rescaleAlgHom μ κ hP x)) := by
  rw [contentRescaleAlgEquiv, IsIdempotentElem.cornerAlgEquiv_compress, rescaleAlgEquiv_mkAlgHom]

/-- Rescaling a cyclotomic block preserves and reflects its word-degree spans. -/
theorem contentRescaleAlgEquiv_mem_contentGradedPiece_iff (ν : I →₀ ℕ) {d : ℤ}
    {x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner} :
    contentRescaleAlgEquiv hP ν x ∈ contentGradedPiece P Λ ν d ↔
      x ∈ contentGradedPiece P' Λ ν d := by
  simp only [mem_contentGradedPiece_iff, val_contentRescaleAlgEquiv_apply,
    rescaleAlgEquiv_mem_gradedPiece_iff]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

namespace TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra

open CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [CommRing k] [DecidableEq I] {A : SymmetrizableDatum I}
  {P P' : Parameters A k} {Λ : I → ℕ} {μ : I → kˣ} {κ : ∀ i j : I, i ≠ j → kˣ}
  (hP : P.rescale μ κ = P') (ν : I →₀ ℕ)

/-- Rescaling on the cyclotomic block over an arbitrary colour type. The isomorphism uses the
dot and crossing scales restricted to the colours in the support of the content. -/
def rescaleAlgEquiv :
    ContentCyclotomicQuiverHeckeAlgebra P' Λ ν ≃ₐ[k]
      ContentCyclotomicQuiverHeckeAlgebra P Λ ν :=
  contentRescaleAlgEquiv ((P.restrict_rescale _ μ κ).symm.trans
    (congrArg (fun D ↦ D.restrict (Function.Embedding.subtype (· ∈ ν.support))) hP)) _

/-- On the finite support, the fixed-content rescaling is the rescaling of the cyclotomic
corner by the restricted units. -/
theorem rescaleAlgEquiv_def :
    rescaleAlgEquiv (Λ := Λ) hP ν =
      contentRescaleAlgEquiv ((P.restrict_rescale _ μ κ).symm.trans
        (congrArg (fun D ↦ D.restrict (Function.Embedding.subtype (· ∈ ν.support))) hP)) _ :=
  (rfl)

/-- The inverse of fixed-content rescaling uses the inverse dot and crossing units. -/
@[simp]
theorem rescaleAlgEquiv_symm :
    (rescaleAlgEquiv (Λ := Λ) hP ν).symm =
      rescaleAlgEquiv (Parameters.rescale_inv_of_rescale_eq hP) ν := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  simp only [rescaleAlgEquiv_def, contentRescaleAlgEquiv,
    IsIdempotentElem.val_cornerAlgEquiv_symm_apply, IsIdempotentElem.val_cornerAlgEquiv_apply,
    CyclotomicQuiverHeckeAlgebra.rescaleAlgEquiv_symm]

/-- Rescaling identifies the word-degree pieces of the fixed-content block. -/
theorem rescaleAlgEquiv_mem_contentGradedPiece_iff {d : ℤ}
    {x : ContentCyclotomicQuiverHeckeAlgebra P' Λ ν} :
    rescaleAlgEquiv hP ν x ∈ contentGradedPiece (P.restrict (Function.Embedding.subtype
      (· ∈ ν.support))) (fun c ↦ Λ c) (ν.subtypeDomain (· ∈ ν.support)) d ↔
    x ∈ contentGradedPiece (P'.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (fun c ↦ Λ c) (ν.subtypeDomain (· ∈ ν.support)) d := by
  rw [rescaleAlgEquiv_def, contentRescaleAlgEquiv_mem_contentGradedPiece_iff]

variable [Fact P.IsHomogeneous] [Fact P'.IsHomogeneous]

/-- Rescaling between fixed-content blocks as a graded algebra map for homogeneous parameters.
It is bijective, with underlying algebra equivalence `rescaleAlgEquiv`. -/
def rescaleGradedAlgHom :
    contentGradedPiece (P'.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (fun c ↦ Λ c) (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support)) →ₐᵍ[k]
    contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (fun c ↦ Λ c) (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support)) where
  toAlgHom := (rescaleAlgEquiv hP ν).toAlgHom
  map_mem := (rescaleAlgEquiv_mem_contentGradedPiece_iff hP ν).mpr

/-- Forgetting the grading gives the underlying algebra rescaling. -/
@[simp]
theorem rescaleGradedAlgHom_toAlgHom :
    (rescaleGradedAlgHom (Λ := Λ) hP ν).toAlgHom = (rescaleAlgEquiv hP ν).toAlgHom :=
  (rfl)

/-- The inverse-unit rescaling followed by rescaling is the identity graded map. -/
@[simp]
theorem rescaleGradedAlgHom_comp_inv :
    (rescaleGradedAlgHom (Λ := Λ) hP ν).comp
        (rescaleGradedAlgHom (Parameters.rescale_inv_of_rescale_eq hP) ν) =
      GradedAlgHom.id k (contentGradedPiece (P.restrict (Function.Embedding.subtype
        (· ∈ ν.support))) (fun c ↦ Λ c) (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support))) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply AlgHom.ext
  intro x
  simp only [GradedAlgHom.comp_toAlgHom, rescaleGradedAlgHom_toAlgHom, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, ← rescaleAlgEquiv_symm hP ν, AlgEquiv.apply_symm_apply,
    GradedAlgHom.id_toAlgHom, AlgHom.id_apply]

end TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra
