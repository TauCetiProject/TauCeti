/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict

/-!
# The presentation of a fixed-content cyclotomic quiver Hecke algebra

An algebra map out of `R^Λ(ν)` is determined by the images of its sequence idempotents, dots
and crossings. To construct the map, check the quiver Hecke relations on the finite support
of `ν`, taking the images of idempotents of other contents to be zero, and check the
cyclotomic relation on each sequence of content `ν`.

The ordinary quiver Hecke presentation gives a map on the strand algebra. It descends through
the cyclotomic ideal, and it takes the content idempotent to one, so it restricts to a unital
map on the content corner. The construction applies to an arbitrary colour type and over an
arbitrary commutative coefficient ring.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic presentation.
-/

public section

noncomputable section

namespace TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra
open CyclotomicQuiverHeckeAlgebra (isIdempotentElem_mkAlgHom_contentIdempotent
  isMulCentral_mkAlgHom_contentIdempotent)

variable {I k : Type*} [DecidableEq I] [CommRing k] {A : SymmetrizableDatum I}
  {P : Parameters A k} {Λ : I → ℕ} {ν : I →₀ ℕ}

/-- The strand algebra on the support of `ν` maps onto `R^Λ(ν)` by the cyclotomic quotient
followed by projection to the content corner. -/
def strandProjection (P : Parameters A k) (Λ : I → ℕ) (ν : I →₀ ℕ) :
    QuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) ν.degree →ₐ[k]
      ContentCyclotomicQuiverHeckeAlgebra P Λ ν :=
  ((isIdempotentElem_mkAlgHom_contentIdempotent _).compressAlgHom k
    (isMulCentral_mkAlgHom_contentIdempotent _)).comp CyclotomicQuiverHeckeAlgebra.mkAlgHom

/-- On a strand-algebra element the projection takes its cyclotomic image and compresses it. -/
@[simp]
theorem strandProjection_apply (x :
    QuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) ν.degree) :
    strandProjection P Λ ν x =
      (isIdempotentElem_mkAlgHom_contentIdempotent _).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom x) := by
  rw [strandProjection, AlgHom.comp_apply, IsIdempotentElem.compressAlgHom_apply]

/-- Every element of the fixed-content quotient has a representative in the strand algebra
on the support of its content. -/
theorem strandProjection_surjective :
    Function.Surjective (strandProjection P Λ ν) :=
  ((isIdempotentElem_mkAlgHom_contentIdempotent _).compressAlgHom_surjective k
    (isMulCentral_mkAlgHom_contentIdempotent _)).comp
      CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective

/-- Sequence idempotents of other contents vanish under the projection. -/
@[simp]
theorem compress_mkAlgHom_e_eq_zero_of_content_ne (i : Fin ν.degree → ν.support)
    (hi : content i ≠ ν.subtypeDomain (· ∈ ν.support)) :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P :=
      P.restrict (Function.Embedding.subtype (· ∈ ν.support))) (Λ := fun c => Λ c)
      (ν.subtypeDomain (· ∈ ν.support))).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (e i)) = 0 := by
  apply Subtype.ext
  rw [IsIdempotentElem.val_compress_of_commute _
    ((isMulCentral_mkAlgHom_contentIdempotent _).comm _), ← map_mul,
    contentIdempotent_mul_e, ite_eq_right hi, map_zero, IsIdempotentElem.Corner.val_zero]

/-- The projected generators satisfy the cyclotomic relation on the first strand. -/
@[simp]
theorem compress_mkAlgHom_y_pow_mul_compress_mkAlgHom_e (r : Fin ν.degree) (hr : (r : ℕ) = 0)
    (i : Fin ν.degree → ν.support) :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P :=
      P.restrict (Function.Embedding.subtype (· ∈ ν.support))) (Λ := fun c => Λ c)
      (ν.subtypeDomain (· ∈ ν.support))).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (y r)) ^ Λ (i r) *
      (isIdempotentElem_mkAlgHom_contentIdempotent _).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (e i)) = 0 := by
  rw [← strandProjection_apply, ← strandProjection_apply, strandProjection, AlgHom.comp_apply,
    AlgHom.comp_apply, ← map_pow, ← map_mul,
    CyclotomicQuiverHeckeAlgebra.mkAlgHom_y_pow_mul_mkAlgHom_e r hr, map_zero]

variable {B : Type*} [Ring B] [Algebra k B]
  {E : (Fin ν.degree → ν.support) → B} {Y : Fin ν.degree → B} {Ψ : Fin (ν.degree - 1) → B}
  (h : Relations (P := P.restrict (Function.Embedding.subtype (· ∈ ν.support))) E Y Ψ)
  (hE : ∀ i, content i ≠ ν.subtypeDomain (· ∈ ν.support) → E i = 0)
  (hΛ : ∀ (r : Fin ν.degree) (_ : (r : ℕ) = 0) (i : Fin ν.degree → ν.support),
    content i = ν.subtypeDomain (· ∈ ν.support) → Y r ^ Λ (i r) * E i = 0)

/-- An assignment satisfying the quiver Hecke relations, the content condition and the
first-dot cyclotomic relation defines an algebra map from the fixed-content quotient. -/
def lift : ContentCyclotomicQuiverHeckeAlgebra P Λ ν →ₐ[k] B := by
  let f := CyclotomicQuiverHeckeAlgebra.lift (Λ := fun i : ν.support ↦ Λ i)
    (QuiverHeckeAlgebra.lift E Y Ψ h) (by
    intro r hr i
    rw [QuiverHeckeAlgebra.lift_y, QuiverHeckeAlgebra.lift_e]
    by_cases hi : content i = ν.subtypeDomain (· ∈ ν.support)
    · exact hΛ r hr i hi
    · rw [hE i hi, mul_zero])
  refine (isIdempotentElem_mkAlgHom_contentIdempotent _).restrictCorner f ?_
  rw [CyclotomicQuiverHeckeAlgebra.lift_mkAlgHom, contentIdempotent_def, map_sum]
  simp only [QuiverHeckeAlgebra.lift_e]
  rw [← h.sum_idempotents]
  exact Finset.sum_filter_of_ne fun i _ hne ↦ not_not.mp fun hi ↦ hne (hE i hi)

/-- On strand-algebra representatives, the cyclotomic lift agrees with the ordinary
quiver Hecke lift. Together with the ordinary lift simp rules, this also simplifies the
images of projected sequence idempotents, dots and crossings. -/
@[simp]
theorem lift_compress_mkAlgHom (x :
    QuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) ν.degree) :
    lift h hE hΛ ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom x)) = QuiverHeckeAlgebra.lift E Y Ψ h x := by
  rw [← strandProjection_apply, lift, strandProjection, AlgHom.comp_apply,
    IsIdempotentElem.restrictCorner_compressAlgHom, CyclotomicQuiverHeckeAlgebra.lift_mkAlgHom]

/-- Maps out of the fixed-content cyclotomic quotient agree if they agree on the projected
idempotents of the chosen content, the projected dots and the projected crossings. -/
@[ext high]
theorem hom_ext {B : Type*} [Semiring B] [Algebra k B]
    {f g : ContentCyclotomicQuiverHeckeAlgebra P Λ ν →ₐ[k] B}
    (he : ∀ i : Seq ν,
      f (strandProjection P Λ ν (e (Seq.supportSeqEquiv ν i).val)) =
        g (strandProjection P Λ ν (e (Seq.supportSeqEquiv ν i).val)))
    (hy : ∀ r, f (strandProjection P Λ ν (y r)) = g (strandProjection P Λ ν (y r)))
    (hψ : ∀ r, f (strandProjection P Λ ν (psi r)) = g (strandProjection P Λ ν (psi r))) :
    f = g := by
  have hfg : f.comp (strandProjection P Λ ν) = g.comp (strandProjection P Λ ν) := by
    apply AlgHom.toRingHom_injective
    refine QuiverHeckeAlgebra.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_) hy hψ
    · simp only [AlgHom.coe_toRingHom, AlgHom.commutes]
    · by_cases hi : content i = ν.subtypeDomain (· ∈ ν.support)
      · simpa only [AlgHom.coe_toRingHom, AlgHom.comp_apply, Equiv.apply_symm_apply] using
          he ((Seq.supportSeqEquiv ν).symm ⟨i, hi⟩)
      · simp [hi]
  exact (AlgHom.cancel_right strandProjection_surjective).mp hfg

end TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra
