/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.BaseChange
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Restrict.BaseChange

/-!
# Scalar extension on the support of a quiver Hecke block

Scalar extension commutes with the fixed-content algebra for an arbitrary colour type.
The comparison uses the corner scalar-extension equivalence on the finite support of the
content and the commutation of parameter restriction with coefficient change.

See R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the presentation
underlying coefficient change.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k k' : Type*} [DecidableEq I] [CommRing k] [CommRing k'] [Algebra k k']
  {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'}
  (hP : P.map (algebraMap k k') = P') (ν : I →₀ ℕ)

/-- Scalar extension of a fixed-content quiver Hecke algebra is the algebra of the
scalar-extended parameters, even for an infinite colour type. -/
def baseChangeAlgEquiv :
    k' ⊗[k] ContentQuiverHeckeAlgebra P ν ≃ₐ[k'] ContentQuiverHeckeAlgebra P' ν :=
  QuiverHeckeAlgebra.contentBaseChangeAlgEquiv
    (P.map_restrict_of_map_eq (algebraMap k k') hP _)
    (ν.subtypeDomain (· ∈ ν.support))

/-- In the ambient support algebra, the comparison tensors the corner inclusion
and then applies scalar extension. -/
@[simp]
theorem val_baseChangeAlgEquiv_apply (x : k' ⊗[k] ContentQuiverHeckeAlgebra P ν) :
    (baseChangeAlgEquiv hP ν x).val =
      QuiverHeckeAlgebra.baseChangeAlgEquiv
        (P.map_restrict_of_map_eq (algebraMap k k') hP _)
        ((IsIdempotentElem.cornerValLinearMap (R := k)
          (isIdempotentElem_contentIdempotent
            (ν.subtypeDomain (· ∈ ν.support)))).baseChange k' x) :=
  QuiverHeckeAlgebra.val_contentBaseChangeAlgEquiv_apply _ _ _

/-- On pure tensors the comparison applies coefficient change on the support of the content. -/
@[simp 1100]
theorem val_baseChangeAlgEquiv_tmul (a : k') (x : ContentQuiverHeckeAlgebra P ν) :
    (baseChangeAlgEquiv hP ν (a ⊗ₜ[k] x)).val =
      a • QuiverHeckeAlgebra.map (algebraMap k k')
        (P.map_restrict_of_map_eq (algebraMap k k') hP _)
        x.val :=
  QuiverHeckeAlgebra.val_contentBaseChangeAlgEquiv_tmul _ _ _ _

/-- Compression on the support commutes with scalar extension. -/
@[simp]
theorem baseChangeAlgEquiv_tmul_compress (a : k')
    (z : QuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      ν.degree) :
    baseChangeAlgEquiv hP ν
        (a ⊗ₜ[k] (isIdempotentElem_contentIdempotent
          (ν.subtypeDomain (· ∈ ν.support))).compress z) =
      a • (isIdempotentElem_contentIdempotent (ν.subtypeDomain (· ∈ ν.support))).compress
        (QuiverHeckeAlgebra.map (algebraMap k k')
          (P.map_restrict_of_map_eq (algebraMap k k') hP _) z) :=
  QuiverHeckeAlgebra.contentBaseChangeAlgEquiv_tmul_compress _ _ _ _

/-- The inverse comparison sends a compressed coefficient image to its original pure tensor. -/
@[simp 1100]
theorem baseChangeAlgEquiv_symm_compress_map
    (z : QuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      ν.degree) :
    (baseChangeAlgEquiv hP ν).symm
        ((isIdempotentElem_contentIdempotent (ν.subtypeDomain (· ∈ ν.support))).compress
          (QuiverHeckeAlgebra.map (algebraMap k k')
            (P.map_restrict_of_map_eq (algebraMap k k') hP _) z)) =
      1 ⊗ₜ[k] (isIdempotentElem_contentIdempotent (ν.subtypeDomain (· ∈ ν.support))).compress z :=
  QuiverHeckeAlgebra.contentBaseChangeAlgEquiv_symm_compress_map _ _ _

/-- The inverse comparison tensors compression after applying the ambient inverse on the support. -/
@[simp]
theorem baseChangeAlgEquiv_symm_apply (x : ContentQuiverHeckeAlgebra P' ν) :
    (baseChangeAlgEquiv hP ν).symm x =
      (isIdempotentElem_contentIdempotent
        (ν.subtypeDomain (· ∈ ν.support))).compressLinearMap (R := k).baseChange k'
        ((QuiverHeckeAlgebra.baseChangeAlgEquiv
          (P.map_restrict_of_map_eq (algebraMap k k') hP _)).symm
          x.val) :=
  QuiverHeckeAlgebra.contentBaseChangeAlgEquiv_symm_apply _ _ _

section Embedding

variable {J : Type*} [Fintype J] [DecidableEq J] {B : SymmetrizableDatum J}
  {Q : Parameters B k} {Q' : Parameters B k'} (hQ : Q.map (algebraMap k k') = Q')
  (f : J ↪ I) (h : ∀ i j, P.Q (f i) (f j) = Q.Q i j)
  {μ : J →₀ ℕ} (hμ : μ.embDomain f = ν)

/-- Computing a fixed-content algebra on a larger finite colour set commutes with
scalar extension. -/
theorem algEquivOfEmbedding_symm_contentBaseChangeAlgEquiv
    (x : k' ⊗[k] (isIdempotentElem_contentIdempotent (P := Q) (n := ν.degree) μ).Corner) :
    (algEquivOfEmbedding f (Parameters.Q_comp_eq_of_map_eq (algebraMap k k') hP hQ f h)
      hμ).symm (contentBaseChangeAlgEquiv hQ μ x) =
      baseChangeAlgEquiv hP ν
        (Algebra.TensorProduct.map (AlgHom.id k' k')
          (algEquivOfEmbedding f h hμ).symm.toAlgHom x) := by
  let : Module k (ContentQuiverHeckeAlgebra P' ν) := Module.compHom _ (algebraMap k k')
  let : IsScalarTower k k' (ContentQuiverHeckeAlgebra P' ν) := IsScalarTower.of_compHom k k' _
  apply LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.ext
    (g := (algEquivOfEmbedding f (Parameters.Q_comp_eq_of_map_eq (algebraMap k k') hP hQ f h)
        hμ).symm.toLinearMap.comp
      (contentBaseChangeAlgEquiv hQ μ).toLinearMap)
    (h := (baseChangeAlgEquiv hP ν).toLinearMap.comp
      (Algebra.TensorProduct.map (AlgHom.id k' k')
        (algEquivOfEmbedding f h hμ).symm.toAlgHom).toLinearMap) ?_) x
  intro a z
  apply Subtype.ext
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
    val_algEquivOfEmbedding_symm_apply, val_contentBaseChangeAlgEquiv_tmul,
    _root_.map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
    val_baseChangeAlgEquiv_tmul]
  rw [restrictColors_map]

end Embedding

end TauCeti.KLR.ContentQuiverHeckeAlgebra
