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

variable {I k k' : Type*} [DecidableEq I] [CommRing k] [CommRing k'] [Algebra k k']
  {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'}
  (hP : P.map (algebraMap k k') = P') (ν : I →₀ ℕ)

/-- Scalar extension of a fixed-content quiver Hecke algebra is the algebra of the
scalar-extended parameters, even for an infinite colour type. -/
def baseChangeAlgEquiv :
    k' ⊗[k] ContentQuiverHeckeAlgebra P ν ≃ₐ[k'] ContentQuiverHeckeAlgebra P' ν :=
  QuiverHeckeAlgebra.contentBaseChangeAlgEquiv
    ((P.restrict_map _ _).symm.trans
      (congrArg (fun Q => Q.restrict (Function.Embedding.subtype (· ∈ ν.support))) hP))
    (ν.subtypeDomain (· ∈ ν.support))

/-- On pure tensors the comparison applies coefficient change on the support of the content. -/
@[simp]
theorem val_baseChangeAlgEquiv_tmul (a : k') (x : ContentQuiverHeckeAlgebra P ν) :
    (baseChangeAlgEquiv hP ν (a ⊗ₜ[k] x)).val =
      a • QuiverHeckeAlgebra.map (algebraMap k k')
        ((P.restrict_map _ _).symm.trans
          (congrArg (fun Q => Q.restrict (Function.Embedding.subtype (· ∈ ν.support))) hP))
        x.val :=
  QuiverHeckeAlgebra.val_contentBaseChangeAlgEquiv_tmul _ _ _ _

section Embedding

open QuiverHeckeAlgebra

variable {J : Type*} [Fintype J] [DecidableEq J] {B : SymmetrizableDatum J}
  {Q : Parameters B k} {Q' : Parameters B k'} (hQ : Q.map (algebraMap k k') = Q')
  (f : J ↪ I) (h : ∀ i j, P.Q (f i) (f j) = Q.Q i j)
  (h' : ∀ i j, P'.Q (f i) (f j) = Q'.Q i j) {μ : J →₀ ℕ} (hμ : μ.embDomain f = ν)

/-- Computing a fixed-content algebra on a larger finite colour set commutes with
scalar extension. -/
theorem algEquivOfEmbedding_symm_contentBaseChangeAlgEquiv
    (x : k' ⊗[k] (isIdempotentElem_contentIdempotent (P := Q) (n := ν.degree) μ).Corner) :
    (algEquivOfEmbedding f h' hμ).symm (contentBaseChangeAlgEquiv hQ μ x) =
      baseChangeAlgEquiv hP ν
        (Algebra.TensorProduct.map (AlgHom.id k' k')
          (algEquivOfEmbedding f h hμ).symm.toAlgHom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a z =>
    apply Subtype.ext
    simp only [val_algEquivOfEmbedding_symm_apply, val_contentBaseChangeAlgEquiv_tmul,
      _root_.map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
      val_baseChangeAlgEquiv_tmul]
    rw [restrictColors_map]
  | add x y hx hy => simp [hx, hy]

end Embedding

end TauCeti.KLR.ContentQuiverHeckeAlgebra
