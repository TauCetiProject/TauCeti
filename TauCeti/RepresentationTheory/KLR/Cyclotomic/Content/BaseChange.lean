/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange
public import TauCeti.RepresentationTheory.KLR.Content.BaseChange

/-!
# Scalar extension of fixed-content cyclotomic quotients

The comparison `k' ⊗[k] R^Λ(ν; P) ≃ₐ[k'] R^Λ(ν; P')` follows from scalar extension of
the all-sequence cyclotomic algebra and of idempotent corners. It commutes with the quotient
map from `R(ν)` and allows finite generation, projectivity and freeness of an individual
cyclotomic block to pass to every coefficient specialization. All commutative coefficient
rings and parameter families are allowed; neither flatness nor homogeneity is required.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the presentation
  and change of coefficients.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'} {n : ℕ} {Λ : I → ℕ}

variable [Algebra k k'] (hP : P.map (algebraMap k k') = P')

/-- Scalar extension commutes with the fixed-content cyclotomic quotient `R^Λ(ν)`. -/
def contentBaseChangeAlgEquiv (ν : I →₀ ℕ) :
    k' ⊗[k] (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner
      ≃ₐ[k'] (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner :=
  ((isIdempotentElem_mkAlgHom_contentIdempotent ν).baseChangeCornerAlgEquiv k').trans
    (IsIdempotentElem.cornerAlgEquiv _ _ (baseChangeAlgEquiv hP) (by simp))

/-- The fixed-content cyclotomic comparison on pure tensors is ambient coefficient change. -/
@[simp]
theorem val_contentBaseChangeAlgEquiv_tmul (ν : I →₀ ℕ) (a : k')
    (z : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner) :
    (contentBaseChangeAlgEquiv hP ν (a ⊗ₜ[k] z)).val =
      a • map (algebraMap k k') hP z.val := by
  simp only [contentBaseChangeAlgEquiv, AlgEquiv.trans_apply,
    IsIdempotentElem.val_cornerAlgEquiv_apply,
    IsIdempotentElem.val_baseChangeCornerAlgEquiv_tmul, baseChangeAlgEquiv_tmul]

/-- Compression commutes with scalar extension of a cyclotomic block. -/
@[simp]
theorem contentBaseChangeAlgEquiv_tmul_compress (ν : I →₀ ℕ) (a : k')
    (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    contentBaseChangeAlgEquiv hP ν
        (a ⊗ₜ[k] (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress z) =
      a • (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
        (map (algebraMap k k') hP z) := by
  rw [contentBaseChangeAlgEquiv, AlgEquiv.trans_apply,
    IsIdempotentElem.baseChangeCornerAlgEquiv_tmul_compress,
    IsIdempotentElem.cornerAlgEquiv_compress, baseChangeAlgEquiv_tmul,
    IsIdempotentElem.compress_smul]

/-- The inverse comparison sends the compression of the coefficient image of a cyclotomic
element `z` to one tensored with the compression of `z`. -/
@[simp]
theorem contentBaseChangeAlgEquiv_symm_compress_map (ν : I →₀ ℕ)
    (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    (contentBaseChangeAlgEquiv hP ν).symm
        ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
          (map (algebraMap k k') hP z)) =
      1 ⊗ₜ[k] (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress z := by
  apply (contentBaseChangeAlgEquiv hP ν).injective
  rw [AlgEquiv.apply_symm_apply, contentBaseChangeAlgEquiv_tmul_compress, one_smul]

/-- The comparison for cyclotomic blocks commutes with the quotient maps from the
fixed-content quiver Hecke algebras. -/
theorem contentBaseChangeAlgEquiv_contentMkAlgHom (ν : I →₀ ℕ)
    (x : k' ⊗[k] (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    contentBaseChangeAlgEquiv hP ν
        (Algebra.TensorProduct.map (AlgHom.id k' k') (contentMkAlgHom (Λ := Λ) ν) x) =
      contentMkAlgHom ν (QuiverHeckeAlgebra.contentBaseChangeAlgEquiv hP ν x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a z =>
    apply Subtype.ext
    simp [QuiverHeckeAlgebra.val_contentBaseChangeAlgEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
