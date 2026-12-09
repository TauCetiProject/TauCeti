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

For finite colour sets, the comparison `k' ⊗[k] R^Λ(ν; P) ≃ₐ[k'] R^Λ(ν; P')` follows from
scalar extension of the all-sequence cyclotomic algebra and of idempotent corners. It commutes
with the quotient map from `R(ν)`. This equivalence is the input for transferring finite
generation, projectivity and freeness of a cyclotomic block along coefficient change.
All commutative coefficient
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

/-- Scalar extension commutes with the fixed-content cyclotomic quotient `R^Λ(ν)` for
finite colour sets. -/
def contentBaseChangeAlgEquiv (ν : I →₀ ℕ) :
    k' ⊗[k] (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner
      ≃ₐ[k'] (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent ν).baseChangeCornerAlgEquivOfAlgEquiv k'
    (isIdempotentElem_mkAlgHom_contentIdempotent ν) (baseChangeAlgEquiv hP) (by simp)

/-- In the ambient algebra, the fixed-content comparison tensors the corner inclusion and
then applies the ambient scalar-extension equivalence. -/
@[simp]
theorem val_contentBaseChangeAlgEquiv_apply (ν : I →₀ ℕ)
    (x : k' ⊗[k]
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner) :
    (contentBaseChangeAlgEquiv hP ν x).val =
      baseChangeAlgEquiv hP
        ((IsIdempotentElem.cornerValLinearMap (R := k)
          (isIdempotentElem_mkAlgHom_contentIdempotent ν)).baseChange k' x) := by
  simp only [contentBaseChangeAlgEquiv,
    IsIdempotentElem.val_baseChangeCornerAlgEquivOfAlgEquiv_apply]

/-- The inverse fixed-content comparison applies the ambient inverse and then tensors
compression onto the original corner. -/
@[simp]
theorem contentBaseChangeAlgEquiv_symm_apply (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner) :
    (contentBaseChangeAlgEquiv hP ν).symm x =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).compressLinearMap (R := k).baseChange k'
        ((baseChangeAlgEquiv hP).symm x.val) := by
  simp only [contentBaseChangeAlgEquiv,
    IsIdempotentElem.baseChangeCornerAlgEquivOfAlgEquiv_symm_apply]

/-- The fixed-content cyclotomic comparison on pure tensors is ambient coefficient change. -/
@[simp↓ 1100]
theorem val_contentBaseChangeAlgEquiv_tmul (ν : I →₀ ℕ) (a : k')
    (z : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner) :
    (contentBaseChangeAlgEquiv hP ν (a ⊗ₜ[k] z)).val =
      a • map (algebraMap k k') hP z.val := by
  simp only [contentBaseChangeAlgEquiv,
    IsIdempotentElem.val_baseChangeCornerAlgEquivOfAlgEquiv_tmul,
    baseChangeAlgEquiv_tmul]

/-- Compression commutes with scalar extension of a cyclotomic block. -/
@[simp]
theorem contentBaseChangeAlgEquiv_tmul_compress (ν : I →₀ ℕ) (a : k')
    (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    contentBaseChangeAlgEquiv hP ν
        (a ⊗ₜ[k] (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress z) =
      a • (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
        (map (algebraMap k k') hP z) := by
  simp only [contentBaseChangeAlgEquiv,
    IsIdempotentElem.baseChangeCornerAlgEquivOfAlgEquiv_tmul_compress, baseChangeAlgEquiv_tmul,
    IsIdempotentElem.compress_smul]

/-- The inverse comparison sends the compression of the coefficient image of a cyclotomic
element `z` to one tensored with the compression of `z`. -/
@[simp 1100]
theorem contentBaseChangeAlgEquiv_symm_compress_map (ν : I →₀ ℕ)
    (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    (contentBaseChangeAlgEquiv hP ν).symm
        ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
          (map (algebraMap k k') hP z)) =
      1 ⊗ₜ[k] (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress z := by
  simpa only [contentBaseChangeAlgEquiv, baseChangeAlgEquiv_tmul, one_smul,
    LinearMap.baseChange_tmul,
    IsIdempotentElem.compressLinearMap_apply] using
    IsIdempotentElem.baseChangeCornerAlgEquivOfAlgEquiv_symm_compress
      (isIdempotentElem_mkAlgHom_contentIdempotent ν) k'
      (isIdempotentElem_mkAlgHom_contentIdempotent ν) (baseChangeAlgEquiv hP) (by simp) (1 ⊗ₜ[k] z)

/-- The comparison for cyclotomic blocks commutes with the quotient maps from the
fixed-content quiver Hecke algebras. -/
@[simp]
theorem contentBaseChangeAlgEquiv_contentMkAlgHom (ν : I →₀ ℕ)
    (x : k' ⊗[k] (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    contentBaseChangeAlgEquiv hP ν
        (Algebra.TensorProduct.map (AlgHom.id k' k') (contentMkAlgHom (Λ := Λ) ν) x) =
      contentMkAlgHom ν (QuiverHeckeAlgebra.contentBaseChangeAlgEquiv hP ν x) := by
  let f := (contentBaseChangeAlgEquiv (n := n) (Λ := Λ) hP ν).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k' k') (contentMkAlgHom (Λ := Λ) ν))
  let g : k' ⊗[k] (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner →ₐ[k']
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner :=
    (contentMkAlgHom (P := P') (n := n) (Λ := Λ) ν).comp
      (QuiverHeckeAlgebra.contentBaseChangeAlgEquiv (n := n) hP ν).toAlgHom
  have h : f.toRingHom = g.toRingHom := Algebra.TensorProduct.ringHom_ext
    (RingHom.ext fun a ↦ by
      apply Subtype.ext
      simp [f, g])
    (RingHom.ext fun z ↦ by
      apply Subtype.ext
      simp [f, g])
  exact RingHom.congr_fun h x

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
