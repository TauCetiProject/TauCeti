/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.BaseChange

/-!
# Scalar extension of fixed-content cyclotomic quotients

For finite colour sets, the comparison `k' ⊗[k] R^Λ(ν; P) ≃ₐ[k'] R^Λ(ν; P')` follows from
scalar extension of the all-sequence cyclotomic algebra and of idempotent corners. It commutes
with the quotient map from `R(ν)` and allows finite generation, projectivity and freeness of an
individual cyclotomic block to pass to every coefficient specialization. All commutative coefficient
rings and parameter families are allowed; neither flatness nor homogeneity is required.

Along a surjective coefficient map, `contentQuotientKerEquiv` identifies the specialized block
with the original block modulo the coefficient kernel times that block. Its representative
formula agrees with ambient coefficient change. The construction follows the ambient
`CyclotomicQuiverHeckeAlgebra.quotientKerEquiv`.

For arbitrary colour sets, the comparison on the finite support of the content gives
`ContentCyclotomicQuiverHeckeAlgebra.baseChangeAlgEquiv`. It also commutes with the quotient map.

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
  ((isIdempotentElem_mkAlgHom_contentIdempotent ν).baseChangeCornerAlgEquiv k').trans
    (IsIdempotentElem.cornerAlgEquiv _ _ (baseChangeAlgEquiv hP) (by simp))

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
  simp only [contentBaseChangeAlgEquiv, AlgEquiv.trans_apply,
    IsIdempotentElem.val_cornerAlgEquiv_apply,
    IsIdempotentElem.val_baseChangeCornerAlgEquiv_apply]

/-- The inverse fixed-content comparison applies the ambient inverse and then tensors
compression onto the original corner. -/
@[simp]
theorem contentBaseChangeAlgEquiv_symm_apply (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν).Corner) :
    (contentBaseChangeAlgEquiv hP ν).symm x =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).compressLinearMap (R := k).baseChange k'
        ((baseChangeAlgEquiv hP).symm x.val) := by
  simp only [contentBaseChangeAlgEquiv, AlgEquiv.symm_trans_apply,
    IsIdempotentElem.baseChangeCornerAlgEquiv_symm_apply,
    IsIdempotentElem.val_cornerAlgEquiv_symm_apply]

/-- The fixed-content cyclotomic comparison on pure tensors is ambient coefficient change. -/
@[simp 1100]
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
@[simp 1100]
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

section SurjectiveScalarExtension

variable (hf : Function.Surjective (algebraMap k k')) (ν : I →₀ ℕ)
  [Module k (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P') (n := n) (Λ := Λ) ν).Corner]
  [IsScalarTower k k' (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P') (n := n) (Λ := Λ) ν).Corner]

/-- Along a surjective coefficient map, the fixed-content cyclotomic algebra reduces modulo
exactly the coefficient kernel times that block. No flatness assumption is required. -/
def contentQuotientKerEquiv :
    ((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner ⧸
      (RingHom.ker (algebraMap k k') • ⊤ : Submodule k
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner))
      ≃ₗ[k] (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P') (n := n) (Λ := Λ) ν).Corner :=
  (TensorProduct.quotTensorEquivQuotSMul _ _).symm ≪≫ₗ
    (Ideal.quotientKerAlgEquivOfSurjective
      (f := Algebra.ofId k k') hf).toLinearEquiv.rTensor _ ≪≫ₗ
    (contentBaseChangeAlgEquiv (Λ := Λ) hP ν).toLinearEquiv.restrictScalars k

/-- On representatives the block reduction agrees with ambient coefficient change. -/
@[simp]
theorem val_contentQuotientKerEquiv_mk
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner) :
    (contentQuotientKerEquiv hP hf ν (Submodule.Quotient.mk x)).val =
      map (algebraMap k k') hP x.val := by
  rw [contentQuotientKerEquiv, LinearEquiv.trans_apply]
  erw [LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    LinearEquiv.rTensor_tmul]
  simp only [LinearEquiv.restrictScalars_apply, AlgEquiv.toLinearEquiv_apply,
    val_contentBaseChangeAlgEquiv_tmul]
  erw [AlgEquiv.toLinearEquiv_apply, map_one, one_smul]

/-- The inverse block reduction sends a compressed coefficient image to the class of
the compressed original element. -/
@[simp]
theorem contentQuotientKerEquiv_symm_compress_map (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    (contentQuotientKerEquiv hP hf ν).symm
        ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
          (map (algebraMap k k') hP z)) =
      Submodule.Quotient.mk ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compress z) := by
  apply (contentQuotientKerEquiv hP hf ν).injective
  apply Subtype.ext
  simp [IsIdempotentElem.val_compress]

end SurjectiveScalarExtension

omit [Algebra k k'] in
/-- Coefficient change kills a block element exactly when it belongs to the coefficient
kernel times that block, rather than merely to the kernel times the ambient algebra. -/
theorem map_val_eq_zero_iff (f : k →+* k') (hP : P.map f = P')
    (hf : Function.Surjective f) (ν : I →₀ ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner) :
    map f hP x.val = 0 ↔
      x ∈ (RingHom.ker f • ⊤ : Submodule k
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner) := by
  let : Algebra k k' := f.toAlgebra
  let : Module k (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P') (n := n) (Λ := Λ) ν).Corner := Module.compHom _ (algebraMap k k')
  let : IsScalarTower k k' (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P') (n := n) (Λ := Λ) ν).Corner :=
    IsScalarTower.of_compHom k k' _
  have hx := val_contentQuotientKerEquiv_mk (k := k) (k' := k') hP hf ν x
  simp only [RingHom.algebraMap_toAlgebra] at hx
  rw [← hx]
  have hz (z : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P') (n := n) (Λ := Λ) ν).Corner) : z.val = 0 ↔ z = 0 := by
    rw [← IsIdempotentElem.Corner.val_zero (he :=
      isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ) ν)]
    exact Subtype.val_inj
  rw [hz, _root_.map_eq_zero_iff _ (contentQuotientKerEquiv hP hf ν).injective]
  exact Submodule.Quotient.mk_eq_zero _

omit [Algebra k k'] in
/-- Cyclotomic colour restriction commutes with arbitrary coefficient change. -/
theorem restrictColors_map {J : Type*} [Fintype J] [DecidableEq J]
    {B : SymmetrizableDatum J} {Q : Parameters B k} {Q' : Parameters B k'}
    {Λ' : J → ℕ} (g : k →+* k') (hP : P.map g = P') (hQ : Q.map g = Q')
    (f : J ↪ I) (h : ∀ i j, P.Q (f i) (f j) = Q.Q i j)
    (hΛ : ∀ j, Λ (f j) = Λ' j) (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    restrictColors f (Parameters.map_Q_comp_eq g hP hQ f h) hΛ (map g hP x) =
      map g hQ (restrictColors f h hΛ x) := by
  obtain ⟨w, rfl⟩ := mkAlgHom_surjective x
  simp only [map_mkAlgHom, restrictColors_mkAlgHom]
  rw [QuiverHeckeAlgebra.restrictColors_map]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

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
    ((P.restrict_map _ _).symm.trans
      (congrArg (fun Q => Q.restrict (Function.Embedding.subtype (· ∈ ν.support))) hP))
    (ν.subtypeDomain (· ∈ ν.support))

/-- On pure tensors the comparison applies cyclotomic coefficient change on the support. -/
@[simp]
theorem val_baseChangeAlgEquiv_tmul (a : k') (x : ContentCyclotomicQuiverHeckeAlgebra P Λ ν) :
    (baseChangeAlgEquiv hP ν (a ⊗ₜ[k] x)).val =
      a • CyclotomicQuiverHeckeAlgebra.map (algebraMap k k')
        ((P.restrict_map _ _).symm.trans
          (congrArg (fun Q => Q.restrict (Function.Embedding.subtype (· ∈ ν.support))) hP))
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
          ((P.restrict_map _ _).symm.trans
          (congrArg (fun Q => Q.restrict (Function.Embedding.subtype (· ∈ ν.support))) hP)) z) :=
  CyclotomicQuiverHeckeAlgebra.contentBaseChangeAlgEquiv_tmul_compress _ _ _ _

/-- The inverse comparison sends a compressed coefficient image to its original pure tensor. -/
@[simp 1100]
theorem baseChangeAlgEquiv_symm_compress_map
    (z : CyclotomicQuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      ν.degree (fun c : ν.support => Λ c)) :
    (baseChangeAlgEquiv hP ν).symm
        ((isIdempotentElem_mkAlgHom_contentIdempotent (ν.subtypeDomain (· ∈ ν.support))).compress
          (CyclotomicQuiverHeckeAlgebra.map (algebraMap k k')
            ((P.restrict_map _ _).symm.trans
          (congrArg (fun Q => Q.restrict (Function.Embedding.subtype (· ∈ ν.support))) hP)) z)) =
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
          ((P.restrict_map _ _).symm.trans
          (congrArg (fun Q => Q.restrict (Function.Embedding.subtype (· ∈ ν.support))) hP))).symm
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
  induction x using TensorProduct.inductionOn with
  | tmul a z =>
    apply Subtype.ext
    simp
  | add x y hx hy => simp [hx, hy]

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
    (algEquivOfEmbedding f (Parameters.map_Q_comp_eq (algebraMap k k') hP hQ f h)
      hΛ hμ).symm (contentBaseChangeAlgEquiv hQ μ x) =
      baseChangeAlgEquiv hP ν
        (Algebra.TensorProduct.map (AlgHom.id k' k')
          (algEquivOfEmbedding f h hΛ hμ).symm.toAlgHom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a z =>
    apply Subtype.ext
    simp only [val_algEquivOfEmbedding_symm_apply, val_contentBaseChangeAlgEquiv_tmul,
      _root_.map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
      val_baseChangeAlgEquiv_tmul]
    rw [restrictColors_map]
  | add x y hx hy => simp [hx, hy]

end Embedding

end TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra
