/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Rescale.Grading
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Rescale.Restrict

/-!
# Rescaling fixed-content cyclotomic quiver Hecke algebras

Rescaling commutes with restricting the parameters to the finite support of a content.
Consequently Rouquier's change of normalization on the dots and crossings induces an algebra
isomorphism on the cyclotomic block for arbitrary colour types. It preserves and reflects
the word-degree pieces, giving a degree-preserving isomorphism for homogeneous parameters.
It is compatible with computing the block on any finite set of colours containing the support.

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
@[simp high]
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

/-- The inverse of rescaling a cyclotomic block uses the inverse dot and crossing units. -/
@[simp]
theorem contentRescaleAlgEquiv_symm (ν : I →₀ ℕ) :
    (contentRescaleAlgEquiv (n := n) (Λ := Λ) hP ν).symm =
      contentRescaleAlgEquiv (Parameters.rescale_inv_of_rescale_eq hP) ν := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  simp only [contentRescaleAlgEquiv, IsIdempotentElem.val_cornerAlgEquiv_symm_apply,
    IsIdempotentElem.val_cornerAlgEquiv_apply, rescaleAlgEquiv_symm]

/-- Rescaling a block undoes the rescaling by the inverse units. -/
@[simp]
theorem contentRescaleAlgEquiv_contentRescaleAlgEquiv_inv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner) :
    contentRescaleAlgEquiv hP ν
      (contentRescaleAlgEquiv (Parameters.rescale_inv_of_rescale_eq hP) ν x) = x := by
  rw [← contentRescaleAlgEquiv_symm hP, AlgEquiv.apply_symm_apply]

/-- Rescaling a block by the inverse units undoes the rescaling. -/
theorem contentRescaleAlgEquiv_inv_contentRescaleAlgEquiv (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner) :
    contentRescaleAlgEquiv (Parameters.rescale_inv_of_rescale_eq hP) ν
      (contentRescaleAlgEquiv hP ν x) = x := by
  rw [← contentRescaleAlgEquiv_symm hP, AlgEquiv.symm_apply_apply]

/-- Rescaling a cyclotomic block preserves and reflects its word-degree spans. -/
@[simp high]
theorem contentRescaleAlgEquiv_mem_contentGradedPiece_iff (ν : I →₀ ℕ) {d : ℤ}
    {x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner} :
    contentRescaleAlgEquiv hP ν x ∈ contentGradedPiece P Λ ν d ↔
      x ∈ contentGradedPiece P' Λ ν d := by
  simp only [mem_contentGradedPiece_iff, val_contentRescaleAlgEquiv_apply,
    rescaleAlgEquiv_mem_gradedPiece_iff]

section Homogeneous

variable [Fact P.IsHomogeneous] [Fact P'.IsHomogeneous]

/-- Rescaling between cyclotomic blocks as a graded algebra map for homogeneous parameters.
It is bijective, with underlying algebra equivalence `contentRescaleAlgEquiv`. -/
def contentRescaleGradedAlgHom (ν : I →₀ ℕ) :
    contentGradedPiece P' Λ (n := n) ν →ₐᵍ[k] contentGradedPiece P Λ (n := n) ν where
  toAlgHom := (contentRescaleAlgEquiv hP ν).toAlgHom
  map_mem := (contentRescaleAlgEquiv_mem_contentGradedPiece_iff hP ν).mpr

/-- Forgetting the grading gives the underlying algebra rescaling of the block. -/
@[simp]
theorem contentRescaleGradedAlgHom_toAlgHom (ν : I →₀ ℕ) :
    (contentRescaleGradedAlgHom (n := n) (Λ := Λ) hP ν).toAlgHom =
      (contentRescaleAlgEquiv hP ν).toAlgHom :=
  (rfl)

/-- The graded block rescaling has the same action on elements as the algebra isomorphism. -/
@[simp]
theorem contentRescaleGradedAlgHom_apply (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner) :
    contentRescaleGradedAlgHom hP ν x = contentRescaleAlgEquiv hP ν x :=
  (rfl)

/-- The inverse-unit block rescaling followed by rescaling is the identity graded map. -/
@[simp]
theorem contentRescaleGradedAlgHom_comp_inv (ν : I →₀ ℕ) :
    (contentRescaleGradedAlgHom (n := n) (Λ := Λ) hP ν).comp
        (contentRescaleGradedAlgHom (Parameters.rescale_inv_of_rescale_eq hP) ν) =
      GradedAlgHom.id k (contentGradedPiece P Λ (n := n) ν) := by
  apply GradedAlgHom.ext
  intro x
  simp only [GradedAlgHom.comp_apply, contentRescaleGradedAlgHom_apply,
    contentRescaleAlgEquiv_contentRescaleAlgEquiv_inv, GradedAlgHom.id_apply]

/-- Block rescaling followed by the inverse-unit rescaling is the identity graded map. -/
theorem contentRescaleGradedAlgHom_inv_comp (ν : I →₀ ℕ) :
    (contentRescaleGradedAlgHom (n := n) (Λ := Λ)
        (Parameters.rescale_inv_of_rescale_eq hP) ν).comp (contentRescaleGradedAlgHom hP ν) =
      GradedAlgHom.id k (contentGradedPiece P' Λ (n := n) ν) := by
  apply GradedAlgHom.ext
  intro x
  simp only [GradedAlgHom.comp_apply, contentRescaleGradedAlgHom_apply,
    contentRescaleAlgEquiv_inv_contentRescaleAlgEquiv, GradedAlgHom.id_apply]

end Homogeneous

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
  contentRescaleAlgEquiv (Parameters.rescale_restrict_of_rescale_eq _ hP) _

/-- On the finite support, the fixed-content rescaling is the rescaling of the cyclotomic
corner by the restricted units. -/
theorem rescaleAlgEquiv_def :
    rescaleAlgEquiv (Λ := Λ) hP ν =
      contentRescaleAlgEquiv (Parameters.rescale_restrict_of_rescale_eq _ hP) _ :=
  (rfl)

/-- On underlying elements, the fixed-content rescaling is the cyclotomic rescaling by the
units restricted to the support of the content. -/
@[simp]
theorem val_rescaleAlgEquiv_apply (x : ContentCyclotomicQuiverHeckeAlgebra P' Λ ν) :
    (rescaleAlgEquiv hP ν x).val =
      CyclotomicQuiverHeckeAlgebra.rescaleAlgEquiv
        (Parameters.rescale_restrict_of_rescale_eq
          (Function.Embedding.subtype (· ∈ ν.support)) hP) x.val := by
  rw [rescaleAlgEquiv_def, val_contentRescaleAlgEquiv_apply]

/-- Rescaling a compressed representative is compression of the representative rescaled by the
units restricted to the support of the content. -/
@[simp]
theorem rescaleAlgEquiv_compress_mkAlgHom
    (x : QuiverHeckeAlgebra (P'.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      ν.degree) :
    rescaleAlgEquiv (Λ := Λ) hP ν
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress (mkAlgHom x)) =
      (isIdempotentElem_mkAlgHom_contentIdempotent _).compress
        (mkAlgHom (QuiverHeckeAlgebra.rescaleAlgHom _ _
          (Parameters.rescale_restrict_of_rescale_eq
            (Function.Embedding.subtype (· ∈ ν.support)) hP) x)) := by
  rw [rescaleAlgEquiv_def, contentRescaleAlgEquiv_compress_mkAlgHom]

/-- The inverse of fixed-content rescaling uses the inverse dot and crossing units. -/
@[simp]
theorem rescaleAlgEquiv_symm :
    (rescaleAlgEquiv (Λ := Λ) hP ν).symm =
      rescaleAlgEquiv (Parameters.rescale_inv_of_rescale_eq hP) ν := by
  rw [rescaleAlgEquiv_def, contentRescaleAlgEquiv_symm, rescaleAlgEquiv_def]

/-- Fixed-content rescaling undoes the rescaling by the inverse units. -/
@[simp]
theorem rescaleAlgEquiv_rescaleAlgEquiv_inv (x : ContentCyclotomicQuiverHeckeAlgebra P Λ ν) :
    rescaleAlgEquiv hP ν (rescaleAlgEquiv (Parameters.rescale_inv_of_rescale_eq hP) ν x) = x := by
  rw [← rescaleAlgEquiv_symm hP, AlgEquiv.apply_symm_apply]

/-- Fixed-content rescaling by the inverse units undoes the rescaling. -/
theorem rescaleAlgEquiv_inv_rescaleAlgEquiv (x : ContentCyclotomicQuiverHeckeAlgebra P' Λ ν) :
    rescaleAlgEquiv (Parameters.rescale_inv_of_rescale_eq hP) ν (rescaleAlgEquiv hP ν x) = x := by
  rw [← rescaleAlgEquiv_symm hP, AlgEquiv.symm_apply_apply]

/-- Fixed-content rescaling is computed on any finite set of colours containing the support: the
comparison along `f : J ↪ I` carries it to the rescaling of the corner over `J`, when the scales
on `J` are those on `I` pulled back along `f`. -/
theorem algEquivOfEmbedding_rescaleAlgEquiv {J : Type*} [Fintype J] [DecidableEq J]
    {B : SymmetrizableDatum J} {R R' : Parameters B k} {Λ' : J → ℕ} {μ' : J → kˣ}
    {κ' : ∀ i j : J, i ≠ j → kˣ} {ρ : J →₀ ℕ} (f : J ↪ I)
    (hQ : ∀ i j, P.Q (f i) (f j) = R.Q i j) (hQ' : ∀ i j, P'.Q (f i) (f j) = R'.Q i j)
    (hΛ : ∀ j, Λ (f j) = Λ' j) (hρ : ρ.embDomain f = ν) (hR : R.rescale μ' κ' = R')
    (hμ : ∀ j, μ (f j) = μ' j) (hκ : ∀ i j h, κ (f i) (f j) (f.injective.ne h) = κ' i j h)
    (x : ContentCyclotomicQuiverHeckeAlgebra P' Λ ν) :
    algEquivOfEmbedding f hQ hΛ hρ (rescaleAlgEquiv hP ν x) =
      contentRescaleAlgEquiv hR ρ (algEquivOfEmbedding f hQ' hΛ hρ x) := by
  obtain ⟨z, rfl⟩ := (algEquivOfEmbedding f hQ' hΛ hρ).symm.surjective x
  rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.eq_symm_apply]
  apply Subtype.ext
  rw [val_rescaleAlgEquiv_apply, val_algEquivOfEmbedding_symm_apply,
    val_algEquivOfEmbedding_symm_apply, val_contentRescaleAlgEquiv_apply]
  refine (restrictColors_rescaleAlgEquiv _ _ _ _ hR _ (fun b ↦ ?_) (fun b c h ↦ ?_) z.val).symm
  · simp [← hμ]
  · simp [← hκ]

/-- For finitely many colours, the corner comparison carries fixed-content rescaling to the
rescaling of the corner by the original units. -/
@[simp]
theorem algEquivCorner_rescaleAlgEquiv [Fintype I]
    (x : ContentCyclotomicQuiverHeckeAlgebra P' Λ ν) :
    algEquivCorner P Λ ν (rescaleAlgEquiv hP ν x) =
      contentRescaleAlgEquiv hP ν (algEquivCorner P' Λ ν x) := by
  rw [algEquivCorner_def, algEquivCorner_def]
  exact algEquivOfEmbedding_rescaleAlgEquiv hP ν (Function.Embedding.refl I) _ _ _ _ hP
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) x

/-- Rescaling identifies the word-degree pieces of the fixed-content block. -/
@[simp high]
theorem rescaleAlgEquiv_mem_contentGradedPiece_iff {d : ℤ}
    {x : ContentCyclotomicQuiverHeckeAlgebra P' Λ ν} :
    rescaleAlgEquiv hP ν x ∈ contentGradedPiece (P.restrict (Function.Embedding.subtype
      (· ∈ ν.support))) (fun c ↦ Λ c) (ν.subtypeDomain (· ∈ ν.support)) d ↔
    x ∈ contentGradedPiece (P'.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (fun c ↦ Λ c) (ν.subtypeDomain (· ∈ ν.support)) d := by
  rw [rescaleAlgEquiv_def, contentRescaleAlgEquiv_mem_contentGradedPiece_iff]

variable [Fact (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous]
  [Fact (P'.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous]

/-- Rescaling between fixed-content blocks as a graded algebra map, for parameters homogeneous
on the support of the content.
It is bijective, with underlying algebra equivalence `rescaleAlgEquiv`. -/
def rescaleGradedAlgHom :
    contentGradedPiece (P'.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (fun c ↦ Λ c) (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support)) →ₐᵍ[k]
    contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (fun c ↦ Λ c) (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support)) :=
  contentRescaleGradedAlgHom (Parameters.rescale_restrict_of_rescale_eq _ hP) _

/-- Forgetting the grading gives the underlying algebra rescaling. -/
@[simp]
theorem rescaleGradedAlgHom_toAlgHom :
    (rescaleGradedAlgHom (Λ := Λ) hP ν).toAlgHom = (rescaleAlgEquiv hP ν).toAlgHom :=
  (rfl)

/-- The graded rescaling has the same action on elements as the algebra isomorphism. -/
@[simp]
theorem rescaleGradedAlgHom_apply (x : ContentCyclotomicQuiverHeckeAlgebra P' Λ ν) :
    rescaleGradedAlgHom hP ν x = rescaleAlgEquiv hP ν x :=
  (rfl)

/-- The inverse-unit rescaling followed by rescaling is the identity graded map. -/
@[simp]
theorem rescaleGradedAlgHom_comp_inv :
    (rescaleGradedAlgHom (Λ := Λ) hP ν).comp
        (rescaleGradedAlgHom (Parameters.rescale_inv_of_rescale_eq hP) ν) =
      GradedAlgHom.id k (contentGradedPiece (P.restrict (Function.Embedding.subtype
        (· ∈ ν.support))) (fun c ↦ Λ c) (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support))) := by
  apply GradedAlgHom.ext
  intro x
  simp only [GradedAlgHom.comp_apply, rescaleGradedAlgHom_apply,
    rescaleAlgEquiv_rescaleAlgEquiv_inv, GradedAlgHom.id_apply]

/-- Rescaling followed by the inverse-unit rescaling is the identity graded map. -/
theorem rescaleGradedAlgHom_inv_comp :
    (rescaleGradedAlgHom (Λ := Λ) (Parameters.rescale_inv_of_rescale_eq hP) ν).comp
        (rescaleGradedAlgHom hP ν) =
      GradedAlgHom.id k (contentGradedPiece (P'.restrict (Function.Embedding.subtype
        (· ∈ ν.support))) (fun c ↦ Λ c) (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support))) := by
  apply GradedAlgHom.ext
  intro x
  simp only [GradedAlgHom.comp_apply, rescaleGradedAlgHom_apply,
    rescaleAlgEquiv_inv_rescaleAlgEquiv, GradedAlgHom.id_apply]

end TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra
