/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Basic
public import TauCeti.RepresentationTheory.KLR.BaseChange
public import TauCeti.RingTheory.Idempotents.Corner.BaseChange

/-!
# Scalar extension of fixed-content quiver Hecke algebras

For finite colour sets, coefficient change preserves each content idempotent. The
scalar-extension equivalence for the all-sequence algebra therefore restricts to
`k' ⊗[k] R(ν; P) ≃ₐ[k'] R(ν; P')`, where `P'` is the coefficient change of `P`.
The construction uses scalar extension of idempotent corners, so it holds over arbitrary
commutative rings, without flatness or assumptions on the parameters.

`QuiverHeckeAlgebra.contentBaseChangeAlgEquiv` is characterized on pure tensors by the
ambient coefficient map. Its inverse sends the compression of the coefficient image of `z`
to one tensored with the compression of `z`. These formulas also apply to compressed dots
and crossings, and to the zero corner when the content has the wrong height.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the presentation
  and change of coefficients.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'} {n : ℕ}

/-- Changing coefficients preserves every content idempotent. -/
@[simp]
theorem map_contentIdempotent (f : k →+* k') (hP : P.map f = P') (ν : I →₀ ℕ) :
    map (n := n) f hP (contentIdempotent ν) = contentIdempotent ν := by
  simp only [contentIdempotent_def, map_sum, map_e]

variable [Algebra k k'] (hP : P.map (algebraMap k k') = P')

/-- Scalar extension commutes with the fixed-content algebra `R(ν)` for finite colour sets,
over arbitrary commutative rings and for all parameters. -/
def contentBaseChangeAlgEquiv (ν : I →₀ ℕ) :
    k' ⊗[k] (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner ≃ₐ[k']
      (isIdempotentElem_contentIdempotent (P := P') (n := n) ν).Corner :=
  ((isIdempotentElem_contentIdempotent ν).baseChangeCornerAlgEquiv k').trans
    (IsIdempotentElem.cornerAlgEquiv _ _ (baseChangeAlgEquiv hP) (by simp))

/-- In the ambient algebra, the fixed-content comparison tensors the corner inclusion and
then applies the ambient scalar-extension equivalence. -/
@[simp]
theorem val_contentBaseChangeAlgEquiv_apply (ν : I →₀ ℕ)
    (x : k' ⊗[k] (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    (contentBaseChangeAlgEquiv hP ν x).val =
      baseChangeAlgEquiv hP
        ((isIdempotentElem_contentIdempotent ν).cornerValLinearMap (R := k).baseChange k' x) := by
  simp only [contentBaseChangeAlgEquiv, AlgEquiv.trans_apply,
    IsIdempotentElem.val_cornerAlgEquiv_apply,
    IsIdempotentElem.val_baseChangeCornerAlgEquiv_apply]

/-- The inverse fixed-content comparison applies the ambient inverse and then tensors
compression onto the original corner. -/
@[simp]
theorem contentBaseChangeAlgEquiv_symm_apply (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P') (n := n) ν).Corner) :
    (contentBaseChangeAlgEquiv hP ν).symm x =
      (isIdempotentElem_contentIdempotent ν).compressLinearMap (R := k).baseChange k'
        ((baseChangeAlgEquiv hP).symm x.val) := by
  simp only [contentBaseChangeAlgEquiv, AlgEquiv.symm_trans_apply,
    IsIdempotentElem.baseChangeCornerAlgEquiv_symm_apply,
    IsIdempotentElem.val_cornerAlgEquiv_symm_apply]

/-- The fixed-content comparison on pure tensors agrees with ambient coefficient change. -/
@[simp 1100]
theorem val_contentBaseChangeAlgEquiv_tmul (ν : I →₀ ℕ) (a : k')
    (z : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    (contentBaseChangeAlgEquiv hP ν (a ⊗ₜ[k] z)).val =
      a • map (algebraMap k k') hP z.val := by
  simp only [contentBaseChangeAlgEquiv, AlgEquiv.trans_apply,
    IsIdempotentElem.val_cornerAlgEquiv_apply,
    IsIdempotentElem.val_baseChangeCornerAlgEquiv_tmul, baseChangeAlgEquiv_tmul]

/-- Compressing an ambient element commutes with the fixed-content comparison. -/
@[simp]
theorem contentBaseChangeAlgEquiv_tmul_compress (ν : I →₀ ℕ) (a : k')
    (z : QuiverHeckeAlgebra P n) :
    contentBaseChangeAlgEquiv hP ν
        (a ⊗ₜ[k] (isIdempotentElem_contentIdempotent ν).compress z) =
      a • (isIdempotentElem_contentIdempotent ν).compress
        (map (algebraMap k k') hP z) := by
  rw [contentBaseChangeAlgEquiv, AlgEquiv.trans_apply,
    IsIdempotentElem.baseChangeCornerAlgEquiv_tmul_compress,
    IsIdempotentElem.cornerAlgEquiv_compress, baseChangeAlgEquiv_tmul,
    IsIdempotentElem.compress_smul]

/-- The inverse comparison sends the compression of the coefficient image of `z` to one
tensored with the compression of `z`. -/
@[simp 1100]
theorem contentBaseChangeAlgEquiv_symm_compress_map (ν : I →₀ ℕ)
    (z : QuiverHeckeAlgebra P n) :
    (contentBaseChangeAlgEquiv hP ν).symm
        ((isIdempotentElem_contentIdempotent ν).compress
          (map (algebraMap k k') hP z)) =
      1 ⊗ₜ[k] (isIdempotentElem_contentIdempotent ν).compress z := by
  apply (contentBaseChangeAlgEquiv hP ν).injective
  rw [AlgEquiv.apply_symm_apply, contentBaseChangeAlgEquiv_tmul_compress, one_smul]

end TauCeti.KLR.QuiverHeckeAlgebra
