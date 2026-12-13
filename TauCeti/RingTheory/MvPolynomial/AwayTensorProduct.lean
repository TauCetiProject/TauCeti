/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The tensor square of a localized polynomial ring

For `c ∈ R[X_σ]`, the ring `R[X_{σ ⊕ σ}][1/(c₁ c₂)]`, where `c₁` and `c₂` are the copies of `c`
in the two halves of the variables, contains two copies of `R[X_σ][1/c]`, along the renamings
`Sum.inl` and `Sum.inr` of the variables (`MvPolynomial.awayRenameInl` and
`MvPolynomial.awayRenameInr`). The induced map from the tensor square
`R[X_σ][1/c] ⊗[R] R[X_σ][1/c]` is an isomorphism (`MvPolynomial.awayTensorEquiv`), over every
commutative ring `R` and for every `c`; in particular it is injective
(`MvPolynomial.injective_lift_awayRenameInl_awayRenameInr`).

Geometrically, `R[X_σ][1/c]` is the coordinate ring of the open subscheme `D(c)` of affine space,
and this identifies the coordinate ring of `D(c) × D(c)` with that of the open subscheme
`D(c₁ c₂)` of affine space in two sets of variables. The inverse sends the two halves of the
variables to the variables of the two factors; it is defined on `R[X_{σ ⊕ σ}]` and extends to the
localization because `c₁ c₂` goes to the unit `c ⊗ c`.
-/

public section

open TensorProduct

namespace MvPolynomial

variable {R : Type*} [CommRing R] {σ : Type*} (c : MvPolynomial σ R)

/-- The inclusion of `R[X_σ][1/c]` into `R[X_{σ ⊕ σ}][1/(c₁ c₂)]` along a renaming of the
variables. -/
private noncomputable def awayRename (j : σ → σ ⊕ σ)
    (hj : rename j c ∣ rename Sum.inl c * rename Sum.inr c) :
    Localization.Away c →ₐ[R]
      Localization.Away (rename Sum.inl c * rename Sum.inr c : MvPolynomial (σ ⊕ σ) R) :=
  IsLocalization.Away.liftAlgHom c
    (f := (IsScalarTower.toAlgHom R (MvPolynomial (σ ⊕ σ) R) _).comp (rename j))
    (by
      simpa using isUnit_of_dvd_unit (map_dvd (algebraMap _ _) hj)
        (IsLocalization.Away.algebraMap_isUnit _))

private theorem awayRename_algebraMap (j : σ → σ ⊕ σ)
    (hj : rename j c ∣ rename Sum.inl c * rename Sum.inr c) (x : MvPolynomial σ R) :
    awayRename c j hj (algebraMap _ _ x) = algebraMap _ _ (rename j x) := by
  rw [awayRename, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  rfl

/-- The inclusion of `R[X_σ][1/c]` into `R[X_{σ ⊕ σ}][1/(c₁ c₂)]` as the first factor, renaming the
variables along `Sum.inl`. -/
noncomputable def awayRenameInl :
    Localization.Away c →ₐ[R]
      Localization.Away (rename Sum.inl c * rename Sum.inr c : MvPolynomial (σ ⊕ σ) R) :=
  awayRename c Sum.inl (dvd_mul_right _ _)

/-- The inclusion of `R[X_σ][1/c]` into `R[X_{σ ⊕ σ}][1/(c₁ c₂)]` as the second factor, renaming
the variables along `Sum.inr`. -/
noncomputable def awayRenameInr :
    Localization.Away c →ₐ[R]
      Localization.Away (rename Sum.inl c * rename Sum.inr c : MvPolynomial (σ ⊕ σ) R) :=
  awayRename c Sum.inr (dvd_mul_left _ _)

@[simp]
theorem awayRenameInl_algebraMap (x : MvPolynomial σ R) :
    awayRenameInl c (algebraMap _ _ x) =
      algebraMap (MvPolynomial (σ ⊕ σ) R) _ (rename Sum.inl x) :=
  awayRename_algebraMap c _ _ x

@[simp]
theorem awayRenameInr_algebraMap (x : MvPolynomial σ R) :
    awayRenameInr c (algebraMap _ _ x) =
      algebraMap (MvPolynomial (σ ⊕ σ) R) _ (rename Sum.inr x) :=
  awayRename_algebraMap c _ _ x

/-- The map `R[X_{σ ⊕ σ}] → R[X_σ][1/c] ⊗[R] R[X_σ][1/c]` sending the two halves of the variables
to the variables of the two factors. -/
private noncomputable def toAwayTensor :
    MvPolynomial (σ ⊕ σ) R →ₐ[R] Localization.Away c ⊗[R] Localization.Away c :=
  aeval (Sum.elim (fun i => algebraMap (MvPolynomial σ R) (Localization.Away c) (X i) ⊗ₜ[R] 1)
    fun i => 1 ⊗ₜ[R] algebraMap (MvPolynomial σ R) (Localization.Away c) (X i))

private theorem toAwayTensor_comp_rename_inl :
    (toAwayTensor c).comp (rename Sum.inl) =
      Algebra.TensorProduct.includeLeft.comp
        (IsScalarTower.toAlgHom R _ (Localization.Away c)) := by
  ext i
  simp [toAwayTensor]

private theorem toAwayTensor_comp_rename_inr :
    (toAwayTensor c).comp (rename Sum.inr) =
      Algebra.TensorProduct.includeRight.comp
        (IsScalarTower.toAlgHom R _ (Localization.Away c)) := by
  ext i
  simp [toAwayTensor]

/-- The inverse of `MvPolynomial.awayTensorEquiv`. -/
private noncomputable def awayTensorEquivSymm :
    Localization.Away (rename Sum.inl c * rename Sum.inr c : MvPolynomial (σ ⊕ σ) R) →ₐ[R]
      Localization.Away c ⊗[R] Localization.Away c :=
  IsLocalization.Away.liftAlgHom (rename Sum.inl c * rename Sum.inr c) (f := toAwayTensor c) <| by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
    rw [map_mul, ← AlgHom.comp_apply, toAwayTensor_comp_rename_inl, ← AlgHom.comp_apply,
      toAwayTensor_comp_rename_inr, AlgHom.comp_apply, AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom']
    exact (h.map (Algebra.TensorProduct.includeLeft (S := R))).mul
      (h.map Algebra.TensorProduct.includeRight)

/-- **`R[X_σ][1/c] ⊗[R] R[X_σ][1/c] ≃ R[X_{σ ⊕ σ}][1/(c₁ c₂)]`**, through the two renamings of the
variables, over every commutative ring `R` and for every `c`. -/
noncomputable def awayTensorEquiv :
    Localization.Away c ⊗[R] Localization.Away c ≃ₐ[R]
      Localization.Away (rename Sum.inl c * rename Sum.inr c : MvPolynomial (σ ⊕ σ) R) :=
  AlgEquiv.ofAlgHom (Algebra.TensorProduct.lift (awayRenameInl c) (awayRenameInr c)
      fun _ _ => .all _ _) (awayTensorEquivSymm c)
    (by
      ext (i | i) <;> simp [awayTensorEquivSymm, toAwayTensor, Algebra.algHom])
    (by ext i <;> simp [awayTensorEquivSymm, toAwayTensor, Algebra.algHom])

/-- `MvPolynomial.awayTensorEquiv` is the map induced by the two renamings of the variables. -/
theorem toAlgHom_awayTensorEquiv :
    (awayTensorEquiv c : Localization.Away c ⊗[R] Localization.Away c →ₐ[R] _) =
      Algebra.TensorProduct.lift (awayRenameInl c) (awayRenameInr c) fun _ _ => .all _ _ :=
  AlgEquiv.toAlgHom_ofAlgHom _ _ _ _

@[simp]
theorem awayTensorEquiv_tmul (x y : Localization.Away c) :
    awayTensorEquiv c (x ⊗ₜ[R] y) = awayRenameInl c x * awayRenameInr c y := by
  rw [← AlgEquiv.coe_toAlgHom, toAlgHom_awayTensorEquiv, Algebra.TensorProduct.lift_tmul]

/-- **`R[X_σ][1/c] ⊗[R] R[X_σ][1/c]` embeds in `R[X_{σ ⊕ σ}][1/(c₁ c₂)]`** through the two renamings
of the variables. -/
theorem injective_lift_awayRenameInl_awayRenameInr :
    Function.Injective (Algebra.TensorProduct.lift (awayRenameInl c) (awayRenameInr c)
      fun _ _ => .all _ _) := by
  rw [← toAlgHom_awayTensorEquiv, AlgEquiv.coe_toAlgHom]
  exact (awayTensorEquiv c).injective

end MvPolynomial
