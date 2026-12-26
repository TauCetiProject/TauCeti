/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Restrict.Grading
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Degrees under restriction of fixed-content KLR algebras

The fixed-content colour equivalence preserves and reflects word degrees and identifies
corresponding degree pieces by linear equivalences. This transports graded fixed-content
results to the finite support of a content, even for an infinite original colour set.
The word-degree comparisons hold for arbitrary parameters.

## References

* R. Rouquier, *2-Kac–Moody algebras*, §3.2, for reduction to finitely many colours.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for coloured generator degrees.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I J k : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing k] {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {n : ℕ}
  (f : J ↪ I) (hA : ∀ i j, A.cartan (f i) (f j) = A'.cartan i j)
  (hd : ∀ i, A.symmetrizer (f i) = A'.symmetrizer i)
  (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j)

include hA hd

/-- The fixed-content colour equivalence preserves and reflects word degree. -/
theorem contentRestrictColorsEquiv_mem_contentGradedPiece_iff
    {ν : J →₀ ℕ} {μ : I →₀ ℕ} (hμ : ν.embDomain f = μ) {d : ℤ}
    {x : (isIdempotentElem_contentIdempotent (P := P) (n := n) μ).Corner} :
    contentRestrictColorsEquiv f hQ hμ x ∈ contentGradedPiece P' ν d ↔
      x ∈ contentGradedPiece P μ d := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := exists_gradedPiece_restrictColors_eq f hA hd hQ
      (mem_contentGradedPiece_iff P' ν d _ |>.mp hx)
    have heq : (isIdempotentElem_contentIdempotent μ).compress y = x := by
      apply (contentRestrictColorsEquiv f hQ hμ).injective
      rw [contentRestrictColorsEquiv_compress, hxy]
      exact (isIdempotentElem_contentIdempotent ν).compress_val _
    rw [← heq]
    exact compress_mem_contentGradedPiece P μ hy
  · intro hx
    rw [mem_contentGradedPiece_iff, val_contentRestrictColorsEquiv_apply]
    exact restrictColors_mem_gradedPiece f hA hd hQ
      ((mem_contentGradedPiece_iff P μ d x).mp hx)

/-- The fixed-content equivalence carries each word-degree piece onto its counterpart. -/
@[simp]
theorem map_contentGradedPiece_contentRestrictColorsEquiv
    {ν : J →₀ ℕ} {μ : I →₀ ℕ} (hμ : ν.embDomain f = μ) (d : ℤ) :
    (contentGradedPiece P (n := n) μ d).map
      (contentRestrictColorsEquiv f hQ hμ).toLinearMap = contentGradedPiece P' ν d := by
  ext x
  rw [Submodule.mem_map_equiv]
  simpa only [← AlgEquiv.toLinearEquiv_symm, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.apply_symm_apply] using
    (contentRestrictColorsEquiv_mem_contentGradedPiece_iff f hA hd hQ hμ
      (x := (contentRestrictColorsEquiv f hQ hμ).symm x)).symm

/-- The linear equivalence on each word-degree piece of corresponding content corners. -/
def contentRestrictColorsPieceEquiv {ν : J →₀ ℕ} {μ : I →₀ ℕ}
    (hμ : ν.embDomain f = μ) (d : ℤ) :
    contentGradedPiece P (n := n) μ d ≃ₗ[k] contentGradedPiece P' (n := n) ν d :=
  (contentRestrictColorsEquiv f hQ hμ).toLinearEquiv.ofSubmodules _ _
    (map_contentGradedPiece_contentRestrictColorsEquiv f hA hd hQ hμ d)

/-- The degreewise equivalence is the original content-corner restriction. -/
@[simp]
theorem coe_contentRestrictColorsPieceEquiv_apply {ν : J →₀ ℕ} {μ : I →₀ ℕ}
    (hμ : ν.embDomain f = μ) (d : ℤ) (x : contentGradedPiece P (n := n) μ d) :
    (contentRestrictColorsPieceEquiv f hA hd hQ hμ d x :
      (isIdempotentElem_contentIdempotent (P := P') (n := n) ν).Corner) =
        contentRestrictColorsEquiv f hQ hμ x :=
  LinearEquiv.ofSubmodules_apply ..

/-- The inverse degreewise equivalence is inverse content-corner restriction. -/
@[simp]
theorem coe_contentRestrictColorsPieceEquiv_symm_apply {ν : J →₀ ℕ} {μ : I →₀ ℕ}
    (hμ : ν.embDomain f = μ) (d : ℤ) (x : contentGradedPiece P' (n := n) ν d) :
    ((contentRestrictColorsPieceEquiv f hA hd hQ hμ d).symm x :
      (isIdempotentElem_contentIdempotent (P := P) (n := n) μ).Corner) =
        (contentRestrictColorsEquiv f hQ hμ).symm x :=
  LinearEquiv.ofSubmodules_symm_apply ..

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I J k : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing k]
  {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {ν : I →₀ ℕ} {μ : J →₀ ℕ}

/-- The finite-colour realization of an arbitrary-colour fixed-content algebra preserves and
reflects word degrees. In particular, its grading is independent of the finite colour set
containing the support, provided the Cartan matrix and symmetrizer are retained. -/
theorem algEquivOfEmbedding_mem_contentGradedPiece_iff (f : J ↪ I)
    (hA : ∀ i j, A.cartan (f i) (f j) = A'.cartan i j)
    (hd : ∀ i, A.symmetrizer (f i) = A'.symmetrizer i)
    (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) (hμ : μ.embDomain f = ν)
    {d : ℤ} {x : ContentQuiverHeckeAlgebra P ν} :
    algEquivOfEmbedding f hQ hμ x ∈ contentGradedPiece P' μ d ↔
      x ∈ contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
        (ν.subtypeDomain (· ∈ ν.support)) d := by
  have hA' : ∀ i j, A'.cartan (Finsupp.supportEmbeddingOfEmbDomain hμ i)
      (Finsupp.supportEmbeddingOfEmbDomain hμ j) =
        (A.restrict (Function.Embedding.subtype (· ∈ ν.support))).cartan i j := by
    intro i j
    simp [← hA]
  have hd' : ∀ i, A'.symmetrizer (Finsupp.supportEmbeddingOfEmbDomain hμ i) =
      (A.restrict (Function.Embedding.subtype (· ∈ ν.support))).symmetrizer i := by
    intro i
    simp [← hd]
  have hcancel : contentRestrictColorsEquiv (Finsupp.supportEmbeddingOfEmbDomain hμ)
      (Parameters.Q_supportEmbeddingOfEmbDomain f hQ hμ)
      (Finsupp.embDomain_subtypeDomain_supportEmbeddingOfEmbDomain hμ)
      (algEquivOfEmbedding f hQ hμ x) = x := by
    apply Subtype.ext
    rw [val_contentRestrictColorsEquiv_apply, ← val_algEquivOfEmbedding_symm_apply f hQ hμ]
    exact congrArg Subtype.val ((algEquivOfEmbedding f hQ hμ).symm_apply_apply x)
  simpa only [hcancel] using
    (contentRestrictColorsEquiv_mem_contentGradedPiece_iff
      (Finsupp.supportEmbeddingOfEmbDomain hμ) hA' hd'
      (Parameters.Q_supportEmbeddingOfEmbDomain f hQ hμ)
      (Finsupp.embDomain_subtypeDomain_supportEmbeddingOfEmbDomain hμ)
      (x := algEquivOfEmbedding f hQ hμ x) (d := d)).symm

variable (f : J ↪ I)
  (hA : ∀ i j, A.cartan (f i) (f j) = A'.cartan i j)
  (hd : ∀ i, A.symmetrizer (f i) = A'.symmetrizer i)
  (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) (hμ : μ.embDomain f = ν)

include hA hd

/-- The finite-colour realization carries each word-degree piece onto its counterpart. -/
@[simp]
theorem map_contentGradedPiece_algEquivOfEmbedding (d : ℤ) :
    (contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support)) d).map
      (algEquivOfEmbedding f hQ hμ).toLinearMap = contentGradedPiece P' (n := ν.degree) μ d := by
  ext x
  rw [Submodule.mem_map_equiv]
  simpa only [← AlgEquiv.toLinearEquiv_symm, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.apply_symm_apply] using
    (algEquivOfEmbedding_mem_contentGradedPiece_iff f hA hd hQ hμ
      (x := (algEquivOfEmbedding f hQ hμ).symm x)).symm

/-- The finite-colour realization identifies corresponding word-degree pieces linearly. -/
def algEquivOfEmbeddingPieceEquiv (d : ℤ) :
    contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support)) d ≃ₗ[k]
        contentGradedPiece P' (n := ν.degree) μ d :=
  (algEquivOfEmbedding f hQ hμ).toLinearEquiv.ofSubmodules _ _
    (map_contentGradedPiece_algEquivOfEmbedding f hA hd hQ hμ d)

/-- The degreewise realization is the original finite-colour algebra equivalence. -/
@[simp]
theorem coe_algEquivOfEmbeddingPieceEquiv_apply (d : ℤ)
    (x : contentGradedPiece (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (n := ν.degree) (ν.subtypeDomain (· ∈ ν.support)) d) :
    (algEquivOfEmbeddingPieceEquiv f hA hd hQ hμ d x :
      (isIdempotentElem_contentIdempotent (P := P') μ).Corner) =
        algEquivOfEmbedding f hQ hμ x :=
  LinearEquiv.ofSubmodules_apply ..

/-- The inverse degreewise realization is the inverse finite-colour algebra equivalence. -/
@[simp]
theorem coe_algEquivOfEmbeddingPieceEquiv_symm_apply (d : ℤ)
    (x : contentGradedPiece P' (n := ν.degree) μ d) :
    ((algEquivOfEmbeddingPieceEquiv f hA hd hQ hμ d).symm x :
      ContentQuiverHeckeAlgebra P ν) = (algEquivOfEmbedding f hQ hμ).symm x :=
  LinearEquiv.ofSubmodules_symm_apply ..

end TauCeti.KLR.ContentQuiverHeckeAlgebra
