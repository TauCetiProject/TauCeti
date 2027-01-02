/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.Projection.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.MulLeftRight
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.TensorProduct.LocalRing

/-!
# Scalar extension of idempotent corners

For an idempotent `e` of an `R`-algebra `A` and a commutative `R`-algebra `S`, scalar extension
identifies `S ⊗[R] eAe` with the corner of `S ⊗[R] A` cut out by `1 ⊗ e`.
The comparison sends `s ⊗ a` to `s ⊗ a.val`. No centrality or flatness is required:
compression onto a corner splits its inclusion as an `R`-linear map, and the splitting
survives tensoring.

The main declaration is `IsIdempotentElem.baseChangeCornerAlgEquiv`. This allows coefficient
changes for algebras defined as idempotent blocks to be inherited from an ambient algebra.
For two possibly different idempotents, `AlgEquiv.baseChangeCornerSubmoduleEquiv` gives the
linear comparison for `eAf` along any chosen scalar-extension equivalence of ambient algebras.

If `R = k` is an algebraically closed field, `A` is finite-dimensional and `S = L` is local, then
a local corner of `A` extends to a local corner of `L ⊗[k] A`. Hence each idempotent of `L ⊗[k] A`
is conjugate to `1 ⊗ e` for an idempotent `e` of `A`
(`IsIdempotentElem.exists_units_mul_one_tmul_mul_eq`).
-/

public section

noncomputable section

open scoped TensorProduct

open TauCeti

variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring A] [Algebra R A]

namespace AlgEquiv

variable {B : Type*} [Semiring B] [Algebra S B]

private theorem isProj_baseChange_mulLeftRight {e f : A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    LinearMap.IsProj (cornerSubmodule S ((1 : S) ⊗ₜ[R] e) ((1 : S) ⊗ₜ[R] f))
      ((LinearMap.mulLeftRight R (e, f)).baseChange S) := by
  rw [LinearMap.baseChange_mulLeftRight]
  simpa only [Algebra.TensorProduct.includeRight_apply] using
    isProj_mulLeftRight_cornerSubmodule S
      (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S)))
      (hf.map (Algebra.TensorProduct.includeRight (R := R) (A := S)))

/-- Along an ambient scalar-extension equivalence, extending the two-sided corner `eAf`
gives the corner between the images of the two idempotents. -/
def baseChangeCornerSubmoduleEquiv (E : S ⊗[R] A ≃ₐ[S] B) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    S ⊗[R] cornerSubmodule R e f ≃ₗ[S]
      cornerSubmodule S (E (1 ⊗ₜ[R] e)) (E (1 ⊗ₜ[R] f)) :=
  (isProj_mulLeftRight_cornerSubmodule R he hf).baseChangeEquiv
      (isProj_baseChange_mulLeftRight (S := S) he hf) ≪≫ₗ
    E.toLinearEquiv.ofSubmodules _ _ (E.map_cornerSubmodule _ _)

/-- The corner comparison is induced by tensoring the inclusion into the ambient algebra. -/
theorem coe_baseChangeCornerSubmoduleEquiv_apply (E : S ⊗[R] A ≃ₐ[S] B) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (x : S ⊗[R] cornerSubmodule R e f) :
    (E.baseChangeCornerSubmoduleEquiv he hf x : B) =
      E ((cornerSubmodule R e f).subtype.baseChange S x) := by
  rw [baseChangeCornerSubmoduleEquiv, LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply,
    AlgEquiv.toLinearEquiv_apply, LinearMap.IsProj.coe_baseChangeEquiv_apply]

/-- On pure tensors, the comparison applies the ambient equivalence after including the corner. -/
@[simp]
theorem coe_baseChangeCornerSubmoduleEquiv_tmul (E : S ⊗[R] A ≃ₐ[S] B) {e f : A}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (s : S) (a : cornerSubmodule R e f) :
    (E.baseChangeCornerSubmoduleEquiv he hf (s ⊗ₜ[R] a) : B) = E (s ⊗ₜ[R] (a : A)) := by
  rw [coe_baseChangeCornerSubmoduleEquiv_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply]

/-- Including the inverse corner comparison into the ambient tensor gives the ambient inverse. -/
@[simp]
theorem subtype_baseChange_baseChangeCornerSubmoduleEquiv_symm_apply
    (E : S ⊗[R] A ≃ₐ[S] B) {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (y : cornerSubmodule S (E (1 ⊗ₜ[R] e)) (E (1 ⊗ₜ[R] f))) :
    (cornerSubmodule R e f).subtype.baseChange S ((E.baseChangeCornerSubmoduleEquiv he hf).symm y) =
      E.symm (y : B) := by
  apply E.injective
  rw [← coe_baseChangeCornerSubmoduleEquiv_apply E he hf, LinearEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

end AlgEquiv

namespace IsIdempotentElem

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {e : A} (he : IsIdempotentElem e) (S : Type*) [CommSemiring S] [Algebra R S]

private def tensorCornerLinearEquiv : S ⊗[R] he.Corner ≃ₗ[S]
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner :=
  (he.cornerLinearEquivCornerSubmodule (R := R)).baseChange R S _ _ ≪≫ₗ
    (AlgEquiv.refl : S ⊗[R] A ≃ₐ[S] S ⊗[R] A).baseChangeCornerSubmoduleEquiv he he ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      rw [AlgEquiv.coe_refl, id_eq, Algebra.TensorProduct.includeRight_apply]) ≪≫ₗ
    (cornerLinearEquivCornerSubmodule (R := S)
      (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S)))).symm

private theorem tensorCornerLinearEquiv_val (x : S ⊗[R] he.Corner) :
    (he.tensorCornerLinearEquiv S x).val = (he.cornerValLinearMap (R := R)).baseChange S x := by
  rw [tensorCornerLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, val_cornerLinearEquivCornerSubmodule_symm_apply,
    LinearEquiv.coe_ofEq_apply, AlgEquiv.coe_baseChangeCornerSubmoduleEquiv_apply,
    AlgEquiv.coe_refl, id_eq]
  rw [← LinearEquiv.coe_toLinearMap
    ((he.cornerLinearEquivCornerSubmodule (R := R)).baseChange R S _ _),
    LinearEquiv.coe_baseChange]
  have h : (TauCeti.cornerSubmodule R e e).subtype ∘ₗ
      (he.cornerLinearEquivCornerSubmodule (R := R)).toLinearMap = he.cornerValLinearMap := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
      coe_cornerLinearEquivCornerSubmodule_apply, cornerValLinearMap_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]

private theorem tensorCornerVal_compress (x : S ⊗[R] A) :
    (he.cornerValLinearMap (R := R)).baseChange S ((he.compressLinearMap (R := R)).baseChange S x) =
      (1 ⊗ₜ[R] e) * x * (1 ⊗ₜ[R] e) := by
  have h : (he.cornerValLinearMap (R := R)) ∘ₗ (he.compressLinearMap (R := R)) =
      LinearMap.mulLeftRight R (e, e) := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, cornerValLinearMap_apply, compressLinearMap_apply, val_compress,
      LinearMap.mulLeftRight_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h,
    LinearMap.baseChange_mulLeftRight, LinearMap.mulLeftRight_apply]

/-- Scalar extension commutes with idempotent corners, without centrality or flatness
hypotheses. The forward map is induced by the inclusion of the corner in the ambient algebra. -/
def baseChangeCornerAlgEquiv : S ⊗[R] he.Corner ≃ₐ[S]
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (C := (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner)
    (he.tensorCornerLinearEquiv S)
    (by
      intro s t a b
      apply Subtype.ext
      simp only [Corner.val_mul, tensorCornerLinearEquiv_val, LinearMap.baseChange_tmul,
        cornerValLinearMap_apply, Algebra.TensorProduct.tmul_mul_tmul])
    (by
      apply Subtype.ext
      rw [tensorCornerLinearEquiv_val, LinearMap.baseChange_tmul, cornerValLinearMap_apply,
        Corner.val_one, Corner.val_one, Algebra.TensorProduct.includeRight_apply])

/-- In the ambient algebra, the corner comparison is the scalar extension of the inclusion. -/
@[simp]
theorem val_baseChangeCornerAlgEquiv_apply (x : S ⊗[R] he.Corner) :
    (he.baseChangeCornerAlgEquiv S x).val = (he.cornerValLinearMap (R := R)).baseChange S x := by
  unfold baseChangeCornerAlgEquiv
  refine (congrArg Subtype.val
    (Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply
      (C := (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner)
      (he.tensorCornerLinearEquiv S) _ _ x)).trans ?_
  exact he.tensorCornerLinearEquiv_val S x

/-- On pure tensors the corner comparison is the inclusion on the right factor. -/
theorem val_baseChangeCornerAlgEquiv_tmul (s : S) (a : he.Corner) :
    (he.baseChangeCornerAlgEquiv S (s ⊗ₜ[R] a)).val = s ⊗ₜ[R] a.val := by
  rw [val_baseChangeCornerAlgEquiv_apply, LinearMap.baseChange_tmul, cornerValLinearMap_apply]

/-- The inverse corner comparison is the scalar extension of compression, applied in the
ambient algebra. -/
@[simp]
theorem baseChangeCornerAlgEquiv_symm_apply
    (x : (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).Corner) :
    (he.baseChangeCornerAlgEquiv S).symm x =
      (he.compressLinearMap (R := R)).baseChange S x.val := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [val_baseChangeCornerAlgEquiv_apply, tensorCornerVal_compress,
    ← Algebra.TensorProduct.includeRight_apply,
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).mul_corner_val,
    (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).corner_val_mul]

/-- The corner comparison sends the tensor of a compression to the compression of the
tensor. -/
@[simp]
theorem baseChangeCornerAlgEquiv_tmul_compress (s : S) (a : A) :
    he.baseChangeCornerAlgEquiv S (s ⊗ₜ[R] he.compress a) =
      (he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).compress (s ⊗ₜ[R] a) := by
  apply Subtype.ext
  rw [val_baseChangeCornerAlgEquiv_tmul, val_compress, val_compress,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The inverse corner comparison sends compression of an ambient tensor to scalar-extended
compression. -/
-- Simplify before includeRight_apply normalizes the compression's idempotent.
@[simp↓ 1100]
theorem baseChangeCornerAlgEquiv_symm_compress (x : S ⊗[R] A) :
    (he.baseChangeCornerAlgEquiv S).symm
        ((he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).compress x) =
      (he.compressLinearMap (R := R)).baseChange S x := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [val_baseChangeCornerAlgEquiv_apply, tensorCornerVal_compress, val_compress,
    Algebra.TensorProduct.includeRight_apply]

/-- The inverse corner comparison sends a compressed pure tensor to the tensor of its
compression. -/
@[simp↓ 1200]
theorem baseChangeCornerAlgEquiv_symm_compress_tmul (s : S) (a : A) :
    (he.baseChangeCornerAlgEquiv S).symm
        ((he.map (Algebra.TensorProduct.includeRight (R := R) (A := S))).compress
          (s ⊗ₜ[R] a)) = s ⊗ₜ[R] he.compress a := by
  rw [AlgEquiv.symm_apply_eq, baseChangeCornerAlgEquiv_tmul_compress]

/-- **Idempotents are defined over an algebraically closed field, up to conjugacy.** Let `A` be a
finite-dimensional algebra over an algebraically closed field `k`, and let `L` be a commutative
local `k`-algebra, for instance a field extension of `k`. Every idempotent of `L ⊗[k] A` is
conjugate to `1 ⊗ e` for an idempotent `e` of `A`. This fails if `L` has an idempotent other than
`0` and `1`, already for `A = k`. -/
theorem exists_units_mul_one_tmul_mul_eq {k A L : Type*} [Field k] [IsAlgClosed k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [CommRing L] [IsLocalRing L] [Algebra k L]
    {x : L ⊗[k] A} (hx : IsIdempotentElem x) :
    ∃ (e : A) (v : (L ⊗[k] A)ˣ), IsIdempotentElem e ∧
      (↑v⁻¹ : L ⊗[k] A) * (1 ⊗ₜ[k] e) * (v : L ⊗[k] A) = x := by
  have : IsArtinianRing A := .of_finite k A
  obtain ⟨n, f, hf, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := A)
  have hf' := hf.map (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom
  obtain ⟨t, v, rfl⟩ := hf'.exists_units_mul_mul_eq_sum_of_isLocalRing_corner (fun i ↦ by
    have := hloc i
    have := Algebra.TensorProduct.isLocalRing_of_isAlgClosed (k := k) (A := (hf.idem i).Corner) L
    exact RingEquiv.isLocalRing (A := L ⊗[k] (hf.idem i).Corner)
      ((hf.idem i).baseChangeCornerAlgEquiv L).toRingEquiv) hx
  exact ⟨∑ i ∈ t, f i, v, hf.isIdempotentElem_sum, by simp [TensorProduct.tmul_sum]⟩

end IsIdempotentElem
