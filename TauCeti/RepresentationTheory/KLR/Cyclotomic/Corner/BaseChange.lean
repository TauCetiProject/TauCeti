/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange.Basic
public import TauCeti.RingTheory.Idempotents.Corner.BaseChange

/-!
# Scalar extension of cyclotomic sequence corners

The two-sided summand `e(j) R^Λₙ e(i)` of the cyclotomic quiver Hecke algebra commutes with
extension of scalars, including for nonflat coefficient maps. These summands give the
matrix entries of the pairing on sequence projectives. The comparison acts by coefficient
change on the underlying elements of the cyclotomic quotient.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotient.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k'] [Algebra k k']
  {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'}
  {n : ℕ} {Λ : I → ℕ}

open QuiverHeckeAlgebra in
/-- Scalar extension of a two-sided summand between the sequence idempotents of `j` and `i`. -/
def baseChangeSequenceCornerEquiv (hP : P.map (algebraMap k k') = P') (j i : Fin n → I) :
    k' ⊗[k] cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i)) ≃ₗ[k']
      cornerSubmodule k' (mkAlgHom (Λ := Λ) (e (P := P') j)) (mkAlgHom (e i)) :=
  (baseChangeAlgEquiv (Λ := Λ) hP).baseChangeCornerSubmoduleEquiv
    (isIdempotentElem_mkAlgHom_e P n Λ j) (isIdempotentElem_mkAlgHom_e P n Λ i) ≪≫ₗ
  LinearEquiv.ofEq _ _ (by
    simp only [baseChangeAlgEquiv_tmul, one_smul, map_mkAlgHom, QuiverHeckeAlgebra.map_e])

open QuiverHeckeAlgebra in
/-- In the ambient algebra, the sequence corner comparison tensors the inclusion and then
applies the cyclotomic scalar-extension equivalence. -/
theorem coe_baseChangeSequenceCornerEquiv_apply (hP : P.map (algebraMap k k') = P')
    (j i : Fin n → I)
    (x : k' ⊗[k] cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i))) :
    (baseChangeSequenceCornerEquiv hP j i x : CyclotomicQuiverHeckeAlgebra P' n Λ) =
      baseChangeAlgEquiv hP
        ((cornerSubmodule k (mkAlgHom (e j)) (mkAlgHom (e i))).subtype.baseChange k' x) := by
  rw [baseChangeSequenceCornerEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    AlgEquiv.coe_baseChangeCornerSubmoduleEquiv_apply]

open QuiverHeckeAlgebra in
/-- The sequence corner comparison sends a pure tensor to its coefficient image times the
scalar. -/
@[simp]
theorem coe_baseChangeSequenceCornerEquiv_tmul (hP : P.map (algebraMap k k') = P')
    (j i : Fin n → I) (s : k')
    (x : cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i))) :
    (baseChangeSequenceCornerEquiv hP j i (s ⊗ₜ[k] x) : CyclotomicQuiverHeckeAlgebra P' n Λ) =
      s • map (algebraMap k k') hP (x : CyclotomicQuiverHeckeAlgebra P n Λ) := by
  rw [coe_baseChangeSequenceCornerEquiv_apply, LinearMap.baseChange_tmul,
    Submodule.subtype_apply, baseChangeAlgEquiv_tmul]

open QuiverHeckeAlgebra in
/-- Including the inverse sequence corner comparison into the ambient tensor gives the inverse
cyclotomic scalar-extension equivalence. -/
@[simp]
theorem subtype_baseChange_baseChangeSequenceCornerEquiv_symm_apply
    (hP : P.map (algebraMap k k') = P') (j i : Fin n → I)
    (y : cornerSubmodule k' (mkAlgHom (Λ := Λ) (e (P := P') j)) (mkAlgHom (e i))) :
    (cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i))).subtype.baseChange k'
        ((baseChangeSequenceCornerEquiv hP j i).symm y) =
      (baseChangeAlgEquiv hP).symm (y : CyclotomicQuiverHeckeAlgebra P' n Λ) := by
  apply (baseChangeAlgEquiv hP).injective
  rw [← coe_baseChangeSequenceCornerEquiv_apply hP j i, LinearEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

open QuiverHeckeAlgebra in
/-- The inverse sequence corner comparison sends a coefficient image to its tensor with one. -/
@[simp]
theorem baseChangeSequenceCornerEquiv_symm_map (hP : P.map (algebraMap k k') = P')
    (j i : Fin n → I)
    (x : cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i))) :
    (baseChangeSequenceCornerEquiv hP j i).symm
        ⟨map (algebraMap k k') hP x, by
          simpa only [coe_baseChangeSequenceCornerEquiv_tmul, one_smul] using
            (baseChangeSequenceCornerEquiv hP j i (1 ⊗ₜ[k] x)).property⟩ = 1 ⊗ₜ[k] x := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [coe_baseChangeSequenceCornerEquiv_tmul, one_smul]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
