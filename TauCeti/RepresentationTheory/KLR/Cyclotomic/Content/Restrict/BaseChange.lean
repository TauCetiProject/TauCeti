/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.BaseChange.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Restrict.BaseChange
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.BaseChange

/-!
# Scalar extension on the support of a cyclotomic quiver Hecke block

For arbitrary colour sets, scalar extension on the finite support of the content gives
`ContentCyclotomicQuiverHeckeAlgebra.baseChangeAlgEquiv`. It commutes with the quotient map
and with the comparison on any larger finite colour set.

See S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
Khovanov–Lauda–Rouquier algebras*, §4, for cyclotomic quotients, and R. Rouquier,
*Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for change of coefficients.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra

open CyclotomicQuiverHeckeAlgebra

variable {I k k' : Type*} [DecidableEq I] [CommRing k] [CommRing k'] [Algebra k k']
  {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'} {Λ : I → ℕ}
  (hP : P.map (algebraMap k k') = P') (ν : I →₀ ℕ)

/-- Scalar extension of a fixed-content cyclotomic quotient is the cyclotomic quotient of the
scalar-extended parameters, even for an infinite colour type. -/
def baseChangeAlgEquiv :
    k' ⊗[k] ContentCyclotomicQuiverHeckeAlgebra P Λ ν ≃ₐ[k']
      ContentCyclotomicQuiverHeckeAlgebra P' Λ ν :=
  CyclotomicQuiverHeckeAlgebra.contentBaseChangeAlgEquiv
    (P.map_restrict_of_map_eq (algebraMap k k') hP _)
    (ν.subtypeDomain (· ∈ ν.support))

/-- In the ambient support algebra, the comparison tensors the corner inclusion
and then applies scalar extension. -/
@[simp]
theorem val_baseChangeAlgEquiv_apply (x : k' ⊗[k] ContentCyclotomicQuiverHeckeAlgebra P Λ ν) :
    (baseChangeAlgEquiv hP ν x).val =
      CyclotomicQuiverHeckeAlgebra.baseChangeAlgEquiv
        (P.map_restrict_of_map_eq (algebraMap k k') hP _)
        ((IsIdempotentElem.cornerValLinearMap (R := k)
          (isIdempotentElem_mkAlgHom_contentIdempotent
            (ν.subtypeDomain (· ∈ ν.support)))).baseChange k' x) :=
  CyclotomicQuiverHeckeAlgebra.val_contentBaseChangeAlgEquiv_apply _ _ _

/-- On pure tensors the comparison applies cyclotomic coefficient change on the support. -/
@[simp 1100]
theorem val_baseChangeAlgEquiv_tmul (a : k') (x : ContentCyclotomicQuiverHeckeAlgebra P Λ ν) :
    (baseChangeAlgEquiv hP ν (a ⊗ₜ[k] x)).val =
      a • CyclotomicQuiverHeckeAlgebra.map (algebraMap k k')
        (P.map_restrict_of_map_eq (algebraMap k k') hP _)
        x.val :=
  CyclotomicQuiverHeckeAlgebra.val_contentBaseChangeAlgEquiv_tmul _ _ _ _

/-- Compression on the support commutes with scalar extension. -/
@[simp]
theorem baseChangeAlgEquiv_tmul_compress (a : k')
    (z : CyclotomicQuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      ν.degree (fun c : ν.support => Λ c)) :
    baseChangeAlgEquiv hP ν
        (a ⊗ₜ[k] (isIdempotentElem_mkAlgHom_contentIdempotent
          (ν.subtypeDomain (· ∈ ν.support))).compress z) =
      a • (isIdempotentElem_mkAlgHom_contentIdempotent (ν.subtypeDomain (· ∈ ν.support))).compress
        (CyclotomicQuiverHeckeAlgebra.map (algebraMap k k')
          (P.map_restrict_of_map_eq (algebraMap k k') hP _) z) :=
  CyclotomicQuiverHeckeAlgebra.contentBaseChangeAlgEquiv_tmul_compress _ _ _ _

/-- The inverse comparison sends a compressed coefficient image to its original pure tensor. -/
@[simp 1100]
theorem baseChangeAlgEquiv_symm_compress_map
    (z : CyclotomicQuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      ν.degree (fun c : ν.support => Λ c)) :
    (baseChangeAlgEquiv hP ν).symm
        ((isIdempotentElem_mkAlgHom_contentIdempotent (ν.subtypeDomain (· ∈ ν.support))).compress
          (CyclotomicQuiverHeckeAlgebra.map (algebraMap k k')
            (P.map_restrict_of_map_eq (algebraMap k k') hP _) z)) =
      1 ⊗ₜ[k] (isIdempotentElem_mkAlgHom_contentIdempotent
        (ν.subtypeDomain (· ∈ ν.support))).compress z :=
  CyclotomicQuiverHeckeAlgebra.contentBaseChangeAlgEquiv_symm_compress_map _ _ _

/-- The inverse comparison tensors compression after applying the ambient inverse on the support. -/
@[simp]
theorem baseChangeAlgEquiv_symm_apply (x : ContentCyclotomicQuiverHeckeAlgebra P' Λ ν) :
    (baseChangeAlgEquiv hP ν).symm x =
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (ν.subtypeDomain (· ∈ ν.support))).compressLinearMap (R := k).baseChange k'
        ((CyclotomicQuiverHeckeAlgebra.baseChangeAlgEquiv
          (P.map_restrict_of_map_eq (algebraMap k k') hP _)).symm
          x.val) :=
  CyclotomicQuiverHeckeAlgebra.contentBaseChangeAlgEquiv_symm_apply _ _ _

/-- Scalar extension commutes with the quotient map from the fixed-content quiver Hecke
algebra to its cyclotomic quotient. -/
@[simp]
theorem baseChangeAlgEquiv_contentMkAlgHom (x : k' ⊗[k] ContentQuiverHeckeAlgebra P ν) :
    baseChangeAlgEquiv hP ν
        (Algebra.TensorProduct.map (AlgHom.id k' k')
          (CyclotomicQuiverHeckeAlgebra.contentMkAlgHom
            (Λ := fun c : ν.support => Λ c) (ν.subtypeDomain (· ∈ ν.support))) x) =
      CyclotomicQuiverHeckeAlgebra.contentMkAlgHom (ν.subtypeDomain (· ∈ ν.support))
        (ContentQuiverHeckeAlgebra.baseChangeAlgEquiv hP ν x) := by
  have hx : ContentQuiverHeckeAlgebra.baseChangeAlgEquiv hP ν x =
      QuiverHeckeAlgebra.contentBaseChangeAlgEquiv
        (P.map_restrict_of_map_eq (algebraMap k k') hP _)
        (ν.subtypeDomain (· ∈ ν.support)) x := by
    apply Subtype.ext
    rw [ContentQuiverHeckeAlgebra.val_baseChangeAlgEquiv_apply,
      QuiverHeckeAlgebra.val_contentBaseChangeAlgEquiv_apply]
  rw [hx]
  exact CyclotomicQuiverHeckeAlgebra.contentBaseChangeAlgEquiv_contentMkAlgHom _ _ _

section Embedding

variable {J : Type*} [Fintype J] [DecidableEq J] {B : SymmetrizableDatum J}
  {Q : Parameters B k} {Q' : Parameters B k'} {Λ' : J → ℕ}
  (hQ : Q.map (algebraMap k k') = Q') (f : J ↪ I)
  (h : ∀ i j, P.Q (f i) (f j) = Q.Q i j)
  (hΛ : ∀ j, Λ (f j) = Λ' j) {μ : J →₀ ℕ} (hμ : μ.embDomain f = ν)

/-- Computing a fixed-content cyclotomic quotient on a larger finite colour set commutes
with scalar extension. -/
theorem algEquivOfEmbedding_symm_contentBaseChangeAlgEquiv
    (x : k' ⊗[k]
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := Q) (n := ν.degree)
        (Λ := Λ') μ).Corner) :
    (algEquivOfEmbedding f (Parameters.Q_comp_eq_of_map_eq (algebraMap k k') hP hQ f h)
      hΛ hμ).symm (contentBaseChangeAlgEquiv hQ μ x) =
      baseChangeAlgEquiv hP ν
        (Algebra.TensorProduct.map (AlgHom.id k' k')
          (algEquivOfEmbedding f h hΛ hμ).symm.toAlgHom x) := by
  let : Module k (ContentCyclotomicQuiverHeckeAlgebra P' Λ ν) := Module.compHom _ (algebraMap k k')
  let : IsScalarTower k k' (ContentCyclotomicQuiverHeckeAlgebra P' Λ ν) :=
    IsScalarTower.of_compHom k k' _
  apply LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.ext
    (g := (algEquivOfEmbedding f (Parameters.Q_comp_eq_of_map_eq (algebraMap k k') hP hQ f h)
        hΛ hμ).symm.toLinearMap.comp
      (contentBaseChangeAlgEquiv hQ μ).toLinearMap)
    (h := (baseChangeAlgEquiv hP ν).toLinearMap.comp
      (Algebra.TensorProduct.map (AlgHom.id k' k')
        (algEquivOfEmbedding f h hΛ hμ).symm.toAlgHom).toLinearMap) ?_) x
  intro a z
  apply Subtype.ext
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
    val_algEquivOfEmbedding_symm_apply, val_contentBaseChangeAlgEquiv_tmul,
    _root_.map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
    val_baseChangeAlgEquiv_tmul]
  rw [restrictColors_map]

end Embedding

end TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra
