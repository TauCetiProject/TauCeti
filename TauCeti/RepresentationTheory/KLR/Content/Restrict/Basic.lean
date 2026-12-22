/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.EmbDomain
public import TauCeti.RepresentationTheory.KLR.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Parameters.Restrict
public import TauCeti.RepresentationTheory.KLR.Restrict.Basic

/-!
# Fixed-content quiver Hecke algebras for arbitrary colour sets

A colour sequence of content `ν` only uses the colours in the support of `ν`, and the defining
relations on it only involve the relation polynomials of those colours. So the fixed-content
quiver Hecke algebra `R(ν)` only depends on the restriction of the parameters to the finite set
`supp ν`, and makes sense for an arbitrary, possibly infinite, colour type `I`.

For finite colour sets, an embedding `f : J ↪ I` matching the relation polynomials puts the
content idempotent `e(f ν)` of `Rₙ(P)` below the range idempotent of `f`, and the colour restriction
`Rₙ(P) → Rₙ(P')` restricts to an isomorphism of fixed-content algebras
`R(f ν) ≃ₐ R(ν)` (`TauCeti.KLR.QuiverHeckeAlgebra.contentRestrictColorsEquiv`).

For an arbitrary colour type, `TauCeti.KLR.ContentQuiverHeckeAlgebra P ν` is defined as the
fixed-content algebra of the parameters restricted to `supp ν`. For every finite colour set
`f : J ↪ I` whose range contains `supp ν`, and every parameter family on `J` matching `P` along
`f`, it is the fixed-content algebra on `J` of the content `μ` with `f μ = ν`
(`TauCeti.KLR.ContentQuiverHeckeAlgebra.algEquivOfEmbedding`). When `I` is finite this recovers
the corner `e(ν) Rₙ(P) e(ν)` (`TauCeti.KLR.ContentQuiverHeckeAlgebra.algEquivCorner`). Thus
statements about `R(ν)` reduce to finitely many colours. Everything holds over every commutative
ring and for all parameters.

## References

* R. Rouquier, *2-Kac–Moody algebras*, §3.2, for quiver Hecke algebras on arbitrary colour sets.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the algebras `R(ν)`.
-/

public section

noncomputable section

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I J k : Type*} [CommRing k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {n : ℕ}

/-- The content idempotent of a content pushed forward along an embedding of colours is the sum
of the sequence idempotents of the sequences `f ∘ j` of the original content. -/
theorem contentIdempotent_embDomain (f : J ↪ I) (ν : J →₀ ℕ) :
    contentIdempotent (P := P) (n := n) (ν.embDomain f) = ∑ j with content j = ν, e (f ∘ j) := by
  rw [contentIdempotent_def]
  symm
  refine Finset.sum_nbij (f ∘ ·) (fun j hj => ?_) (f.injective.comp_left.injOn) (fun i hi => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [content_comp_embedding, hj]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    obtain ⟨j, hj, hjν⟩ := exists_comp_eq_of_content_eq_embDomain f hi
    exact ⟨j, by simp [hjν], hj⟩

omit [Fintype J] [DecidableEq J] in
/-- The content idempotent of a content pushed forward along `f` lies below the range idempotent
of `f`. -/
@[simp]
theorem contentIdempotent_embDomain_mul_rangeIdempotent (f : J ↪ I) (ν : J →₀ ℕ) :
    contentIdempotent (P := P) (n := n) (ν.embDomain f) * rangeIdempotent P f =
      contentIdempotent (ν.embDomain f) := by
  classical
  have := Fintype.ofInjective f f.injective
  simp [contentIdempotent_embDomain, Finset.sum_mul]

omit [Fintype J] [DecidableEq J] in
/-- The range idempotent of `f` fixes the content idempotent of a content pushed forward
along `f`. -/
@[simp]
theorem rangeIdempotent_mul_contentIdempotent_embDomain (f : J ↪ I) (ν : J →₀ ℕ) :
    rangeIdempotent P f * contentIdempotent (P := P) (n := n) (ν.embDomain f) =
      contentIdempotent (ν.embDomain f) := by
  rw [← (isMulCentral_contentIdempotent (P := P) (n := n) (ν.embDomain f)).comm,
    contentIdempotent_embDomain_mul_rangeIdempotent]

variable (f : J ↪ I) (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j)

/-- Colour restriction sends the content idempotent of `f ν` to that of `ν`. -/
@[simp]
theorem restrictColors_contentIdempotent_embDomain (ν : J →₀ ℕ) :
    restrictColors (n := n) f hQ (contentIdempotent (ν.embDomain f)) = contentIdempotent ν := by
  rw [contentIdempotent_embDomain, map_sum, contentIdempotent_def]
  simp only [restrictColors_e_comp]

/-- **Fixed-content algebras only see the colours of their content.** For an embedding of colours
`f : J ↪ I` matching the relation polynomials and a content `ν` on `J`, colour restriction is an
isomorphism `R(f ν) ≃ₐ[k] R(ν)` from the fixed-content algebra of `P` of the pushed-forward
content `μ = f ν` to that of `P'`. It sends `e(f ∘ j)` to `e(j)` and fixes dots and crossings. -/
def contentRestrictColorsEquiv {ν : J →₀ ℕ} {μ : I →₀ ℕ} (hμ : ν.embDomain f = μ) :
    (isIdempotentElem_contentIdempotent (P := P) (n := n) μ).Corner ≃ₐ[k]
      (isIdempotentElem_contentIdempotent (P := P') (n := n) ν).Corner :=
  AlgEquiv.ofBijective
    (IsIdempotentElem.cornerAlgHom _ _ (restrictColors f hQ)
      (hμ ▸ restrictColors_contentIdempotent_embDomain f hQ ν))
    ⟨IsIdempotentElem.cornerAlgHom_injective_of_injOn_corner _ _
      (hμ ▸ rangeIdempotent_mul_contentIdempotent_embDomain f ν)
      (hμ ▸ contentIdempotent_embDomain_mul_rangeIdempotent f ν) _
      (injOn_restrictColors_corner f hQ),
    IsIdempotentElem.cornerAlgHom_surjective _ _ _ (restrictColors_surjective f hQ)⟩

@[simp]
theorem val_contentRestrictColorsEquiv_apply {ν : J →₀ ℕ} {μ : I →₀ ℕ} (hμ : ν.embDomain f = μ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) μ).Corner) :
    (contentRestrictColorsEquiv f hQ hμ x).val = restrictColors f hQ x.val :=
  IsIdempotentElem.val_cornerAlgHom_apply _ _ _ _ x

/-- `contentRestrictColorsEquiv` commutes with compression to the fixed-content corners. -/
@[simp]
theorem contentRestrictColorsEquiv_compress {ν : J →₀ ℕ} {μ : I →₀ ℕ} (hμ : ν.embDomain f = μ)
    (x : QuiverHeckeAlgebra P n) :
    contentRestrictColorsEquiv f hQ hμ ((isIdempotentElem_contentIdempotent μ).compress x) =
      (isIdempotentElem_contentIdempotent ν).compress (restrictColors f hQ x) := by
  dsimp only [contentRestrictColorsEquiv, AlgEquiv.ofBijective_apply]
  exact IsIdempotentElem.cornerAlgHom_compress _ _ (restrictColors f hQ)
    (hμ ▸ restrictColors_contentIdempotent_embDomain f hQ ν) x

end QuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k] {A : SymmetrizableDatum I}

/-- **The fixed-content quiver Hecke algebra `R(ν)` for an arbitrary colour type.** It is the
fixed-content algebra `e(ν) Rₙ e(ν)`, with `n` the height of `ν`, of the parameters restricted to
the finite set of colours occurring in `ν`. For finitely many colours it is the corner
`e(ν) Rₙ(P) e(ν)` (`TauCeti.KLR.ContentQuiverHeckeAlgebra.algEquivCorner`). -/
abbrev ContentQuiverHeckeAlgebra (P : Parameters A k) (ν : I →₀ ℕ) : Type _ :=
  (isIdempotentElem_contentIdempotent
    (P := P.restrict (Function.Embedding.subtype (· ∈ ν.support))) (n := ν.degree)
    (ν.subtypeDomain (· ∈ ν.support))).Corner

omit [DecidableEq I] in
/-- Matching relation polynomials remain compatible when pulling back the support of a content. -/
theorem Parameters.Q_supportEmbeddingOfEmbDomain {J : Type*} {A' : SymmetrizableDatum J}
    {P : Parameters A k} {P' : Parameters A' k} {ν : I →₀ ℕ} {μ : J →₀ ℕ}
    (f : J ↪ I) (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) (hμ : μ.embDomain f = ν)
    (i j : ν.support) :
    P'.Q (Finsupp.supportEmbeddingOfEmbDomain hμ i)
        (Finsupp.supportEmbeddingOfEmbDomain hμ j) =
      (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).Q i j := by
  classical
  simp [← hQ]

namespace ContentQuiverHeckeAlgebra

/-- Elements of `R(ν)` are determined by their projections to the sequences of content `ν`. -/
theorem eq_of_forall_mul_e_eq {P : Parameters A k} {ν : I →₀ ℕ}
    {a b : ContentQuiverHeckeAlgebra P ν}
    (h : ∀ i : Seq ν, a.val * e i.toSupport = b.val * e i.toSupport) : a = b := by
  apply Subtype.ext
  apply QuiverHeckeAlgebra.eq_of_forall_mul_e_eq
  intro j
  by_cases hj : content j = ν.subtypeDomain (· ∈ ν.support)
  · obtain ⟨i, rfl⟩ := (Seq.exists_toSupport_eq_iff j).2 hj
    exact h i
  · rw [contentCorner_mul_e_eq_zero _ a j hj, contentCorner_mul_e_eq_zero _ b j hj]

variable {J : Type*} [Fintype J] [DecidableEq J] {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {ν : I →₀ ℕ}
  (f : J ↪ I) (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) {μ : J →₀ ℕ} (hμ : μ.embDomain f = ν)

/-- **`R(ν)` on any finite set of colours containing its support.** For an embedding of a finite
colour set `f : J ↪ I` and parameters `P'` on `J` matching `P` along `f`, the fixed-content algebra
`R(ν)` of `P` is the fixed-content algebra on `J` of the content `μ` with `f μ = ν`. Every sequence
idempotent `e(i)` of `R(ν)` goes to `e(j)` for the sequence `j` with `f ∘ j = i`, and dots and
crossings are fixed. -/
def algEquivOfEmbedding :
    ContentQuiverHeckeAlgebra P ν ≃ₐ[k]
      (isIdempotentElem_contentIdempotent (P := P') (n := ν.degree) μ).Corner :=
  (contentRestrictColorsEquiv (Finsupp.supportEmbeddingOfEmbDomain hμ)
    (Parameters.Q_supportEmbeddingOfEmbDomain f hQ hμ)
    (Finsupp.embDomain_subtypeDomain_supportEmbeddingOfEmbDomain hμ)).symm

/-- The inverse of `algEquivOfEmbedding` is colour restriction along the inverse of `f` on the
colours of `ν`. -/
@[simp]
theorem val_algEquivOfEmbedding_symm_apply
    (x : (isIdempotentElem_contentIdempotent (P := P') (n := ν.degree) μ).Corner) :
    ((algEquivOfEmbedding f hQ hμ).symm x).val =
      restrictColors (Finsupp.supportEmbeddingOfEmbDomain hμ)
        (Parameters.Q_supportEmbeddingOfEmbDomain f hQ hμ)
        x.val := by
  rw [algEquivOfEmbedding, AlgEquiv.symm_symm, val_contentRestrictColorsEquiv_apply]

/-- The comparison sends the compression of a colour restriction back to the original
compressed element. -/
@[simp]
theorem algEquivOfEmbedding_compress_restrictColors (x : QuiverHeckeAlgebra P' ν.degree) :
    algEquivOfEmbedding f hQ hμ
        ((isIdempotentElem_contentIdempotent _).compress
          (restrictColors (Finsupp.supportEmbeddingOfEmbDomain hμ)
            (Parameters.Q_supportEmbeddingOfEmbDomain f hQ hμ) x)) =
      (isIdempotentElem_contentIdempotent μ).compress x := by
  rw [algEquivOfEmbedding, AlgEquiv.symm_apply_eq, contentRestrictColorsEquiv_compress]

/-- `algEquivOfEmbedding` sends `e(i)` to `e(j)` for the sequence `j` with `f ∘ j = i`. -/
theorem algEquivOfEmbedding_compress_e (i : Fin ν.degree → ν.support) (j : Fin ν.degree → J)
    (hij : f ∘ j = Subtype.val ∘ i) :
    algEquivOfEmbedding f hQ hμ ((isIdempotentElem_contentIdempotent _).compress (e i)) =
      (isIdempotentElem_contentIdempotent μ).compress (e j) := by
  have hj := Finsupp.supportEmbeddingOfEmbDomain_comp_eq_of_comp_eq hμ hij
  rw [← algEquivOfEmbedding_compress_restrictColors f hQ hμ (e j), ← hj,
    restrictColors_e_comp]

/-- `algEquivOfEmbedding` fixes the dots. -/
@[simp]
theorem algEquivOfEmbedding_compress_y (r : Fin ν.degree) :
    algEquivOfEmbedding f hQ hμ ((isIdempotentElem_contentIdempotent _).compress (y r)) =
      (isIdempotentElem_contentIdempotent μ).compress (y r) := by
  rw [← algEquivOfEmbedding_compress_restrictColors f hQ hμ (y r), restrictColors_y]

/-- `algEquivOfEmbedding` fixes the crossings. -/
@[simp]
theorem algEquivOfEmbedding_compress_psi (r : Fin (ν.degree - 1)) :
    algEquivOfEmbedding f hQ hμ ((isIdempotentElem_contentIdempotent _).compress (psi r)) =
      (isIdempotentElem_contentIdempotent μ).compress (psi r) := by
  rw [← algEquivOfEmbedding_compress_restrictColors f hQ hμ (psi r), restrictColors_psi]

omit [Fintype J] [DecidableEq J] in
variable (P ν) in
/-- **For finitely many colours, `R(ν)` is the corner `e(ν) Rₙ e(ν)`** of the quiver Hecke algebra
on `n = |ν|` strands. -/
def algEquivCorner [Fintype I] :
    ContentQuiverHeckeAlgebra P ν ≃ₐ[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  algEquivOfEmbedding (Function.Embedding.refl I) (fun _ _ => rfl) (by simp)

omit [Fintype J] [DecidableEq J] in
/-- The corner comparison is the comparison for the identity embedding of colours. -/
theorem algEquivCorner_def [Fintype I] :
    algEquivCorner P ν =
      algEquivOfEmbedding (P' := P) (Function.Embedding.refl I) (fun _ _ => rfl) (by simp) := (rfl)

section Corner

variable [Fintype I]

omit [Fintype J] [DecidableEq J]

/-- `algEquivCorner` sends `e(i)` to `e(i)`, viewed as a sequence of colours of `I`. -/
@[simp]
theorem algEquivCorner_compress_e (i : Fin ν.degree → ν.support) :
    algEquivCorner P ν ((isIdempotentElem_contentIdempotent _).compress (e i)) =
      (isIdempotentElem_contentIdempotent ν).compress (e (Subtype.val ∘ i)) :=
  algEquivOfEmbedding_compress_e _ _ _ i (Subtype.val ∘ i) rfl

/-- `algEquivCorner` fixes the dots. -/
@[simp]
theorem algEquivCorner_compress_y (r : Fin ν.degree) :
    algEquivCorner P ν ((isIdempotentElem_contentIdempotent _).compress (y r)) =
      (isIdempotentElem_contentIdempotent ν).compress (y r) :=
  algEquivOfEmbedding_compress_y _ _ _ r

/-- `algEquivCorner` fixes the crossings. -/
@[simp]
theorem algEquivCorner_compress_psi (r : Fin (ν.degree - 1)) :
    algEquivCorner P ν ((isIdempotentElem_contentIdempotent _).compress (psi r)) =
      (isIdempotentElem_contentIdempotent ν).compress (psi r) :=
  algEquivOfEmbedding_compress_psi _ _ _ r

end Corner

end ContentQuiverHeckeAlgebra

end TauCeti.KLR
