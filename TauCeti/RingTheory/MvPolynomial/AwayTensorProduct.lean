/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The tensor product of two localized polynomial rings

For `c ∈ R[X_σ]` and `d ∈ R[X_τ]`, the ring `R[X_{σ ⊕ τ}][1/(c₁ d₂)]`, where `c₁` and `d₂` are the
images of `c` and `d` under the renamings `Sum.inl` and `Sum.inr` of the variables, contains copies
of `R[X_σ][1/c]` and of `R[X_τ][1/d]`, along these renamings (`MvPolynomial.awayRenameInl` and
`MvPolynomial.awayRenameInr`). The induced map from the tensor product
`R[X_σ][1/c] ⊗[R] R[X_τ][1/d]` is an isomorphism (`MvPolynomial.awayTensorEquiv`), over every
commutative semiring `R` and for every `c` and `d`; in particular it is injective
(`MvPolynomial.injective_lift_awayRenameInl_awayRenameInr`).

Geometrically, `R[X_σ][1/c]` is the coordinate ring of the open subscheme `D(c)` of affine space,
and this identifies the coordinate ring of `D(c) × D(d)` with that of the open subscheme
`D(c₁ d₂)` of affine space in the disjoint union of the two sets of variables. The inverse sends
the two halves of the variables to the variables of the two factors; it is defined on
`R[X_{σ ⊕ τ}]` and extends to the localization because `c₁ d₂` goes to the unit `c ⊗ d`.
-/

public section

open TensorProduct

namespace MvPolynomial

variable {R : Type*} [CommSemiring R] {σ τ : Type*} (c : MvPolynomial σ R) (d : MvPolynomial τ R)

/-- The inclusion of `R[X_σ][1/c]` into `R[X_{σ ⊕ τ}][1/(c₁ d₂)]` as the first factor, renaming the
variables along `Sum.inl`. -/
noncomputable def awayRenameInl :
    Localization.Away c →ₐ[R]
      Localization.Away (rename Sum.inl c * rename Sum.inr d : MvPolynomial (σ ⊕ τ) R) :=
  IsLocalization.Away.liftAlgHom c
    (f := (IsScalarTower.toAlgHom R (MvPolynomial (σ ⊕ τ) R) _).comp (rename Sum.inl))
    (by
      simpa using isUnit_of_dvd_unit (map_dvd (algebraMap _ _) (dvd_mul_right _ _))
        (IsLocalization.Away.algebraMap_isUnit (rename Sum.inl c * rename Sum.inr d)))

/-- The inclusion of `R[X_τ][1/d]` into `R[X_{σ ⊕ τ}][1/(c₁ d₂)]` as the second factor, renaming
the variables along `Sum.inr`. -/
noncomputable def awayRenameInr :
    Localization.Away d →ₐ[R]
      Localization.Away (rename Sum.inl c * rename Sum.inr d : MvPolynomial (σ ⊕ τ) R) :=
  IsLocalization.Away.liftAlgHom d
    (f := (IsScalarTower.toAlgHom R (MvPolynomial (σ ⊕ τ) R) _).comp (rename Sum.inr))
    (by
      simpa using isUnit_of_dvd_unit (map_dvd (algebraMap _ _) (dvd_mul_left _ _))
        (IsLocalization.Away.algebraMap_isUnit (rename Sum.inl c * rename Sum.inr d)))

@[simp]
theorem awayRenameInl_algebraMap (x : MvPolynomial σ R) :
    awayRenameInl c d (algebraMap _ _ x) =
      algebraMap (MvPolynomial (σ ⊕ τ) R) _ (rename Sum.inl x) := by
  simp [awayRenameInl]

@[simp]
theorem awayRenameInr_algebraMap (x : MvPolynomial τ R) :
    awayRenameInr c d (algebraMap _ _ x) =
      algebraMap (MvPolynomial (σ ⊕ τ) R) _ (rename Sum.inr x) := by
  simp [awayRenameInr]

/-- The map `R[X_{σ ⊕ τ}] → R[X_σ][1/c] ⊗[R] R[X_τ][1/d]` sending the two halves of the variables
to the variables of the two factors. -/
private noncomputable def toAwayTensor :
    MvPolynomial (σ ⊕ τ) R →ₐ[R] Localization.Away c ⊗[R] Localization.Away d :=
  aeval (Sum.elim (fun i => algebraMap (MvPolynomial σ R) (Localization.Away c) (X i) ⊗ₜ[R] 1)
    fun i => 1 ⊗ₜ[R] algebraMap (MvPolynomial τ R) (Localization.Away d) (X i))

private theorem toAwayTensor_comp_rename_inl :
    (toAwayTensor c d).comp (rename Sum.inl) =
      Algebra.TensorProduct.includeLeft.comp
        (IsScalarTower.toAlgHom R _ (Localization.Away c)) := by
  ext i
  simp [toAwayTensor]

private theorem toAwayTensor_comp_rename_inr :
    (toAwayTensor c d).comp (rename Sum.inr) =
      Algebra.TensorProduct.includeRight.comp
        (IsScalarTower.toAlgHom R _ (Localization.Away d)) := by
  ext i
  simp [toAwayTensor]

/-- The inverse of `MvPolynomial.awayTensorEquiv`. -/
private noncomputable def awayTensorEquivSymm :
    Localization.Away (rename Sum.inl c * rename Sum.inr d : MvPolynomial (σ ⊕ τ) R) →ₐ[R]
      Localization.Away c ⊗[R] Localization.Away d :=
  IsLocalization.Away.liftAlgHom (rename Sum.inl c * rename Sum.inr d)
      (f := toAwayTensor c d) <| by
    have hc := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
    have hd := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
    simp only [map_mul, ← AlgHom.comp_apply, toAwayTensor_comp_rename_inl,
      toAwayTensor_comp_rename_inr]
    simpa using (hc.map (Algebra.TensorProduct.includeLeft (S := R))).mul
      (hd.map (Algebra.TensorProduct.includeRight (R := R) (A := Localization.Away c)))

/-- **`R[X_σ][1/c] ⊗[R] R[X_τ][1/d] ≃ R[X_{σ ⊕ τ}][1/(c₁ d₂)]`**, through the two renamings of the
variables, over every commutative semiring `R` and for every `c` and `d`. -/
noncomputable def awayTensorEquiv :
    Localization.Away c ⊗[R] Localization.Away d ≃ₐ[R]
      Localization.Away (rename Sum.inl c * rename Sum.inr d : MvPolynomial (σ ⊕ τ) R) :=
  AlgEquiv.ofAlgHom (Algebra.TensorProduct.lift (awayRenameInl c d) (awayRenameInr c d)
      fun _ _ => .all _ _) (awayTensorEquivSymm c d)
    (by
      ext (i | i) <;> simp [awayTensorEquivSymm, toAwayTensor, Algebra.algHom])
    (by ext i <;> simp [awayTensorEquivSymm, toAwayTensor, Algebra.algHom])

/-- `MvPolynomial.awayTensorEquiv` is the map induced by the two renamings of the variables. -/
theorem toAlgHom_awayTensorEquiv :
    (awayTensorEquiv c d : Localization.Away c ⊗[R] Localization.Away d →ₐ[R] _) =
      Algebra.TensorProduct.lift (awayRenameInl c d) (awayRenameInr c d) fun _ _ => .all _ _ :=
  AlgEquiv.toAlgHom_ofAlgHom _ _ _ _

@[simp]
theorem awayTensorEquiv_tmul (x : Localization.Away c) (y : Localization.Away d) :
    awayTensorEquiv c d (x ⊗ₜ[R] y) = awayRenameInl c d x * awayRenameInr c d y := by
  rw [← AlgEquiv.coe_toAlgHom, toAlgHom_awayTensorEquiv, Algebra.TensorProduct.lift_tmul]

@[simp]
theorem awayTensorEquiv_symm_awayRenameInl (x : Localization.Away c) :
    (awayTensorEquiv c d).symm (awayRenameInl c d x) = x ⊗ₜ[R] 1 := by
  rw [AlgEquiv.symm_apply_eq, awayTensorEquiv_tmul, map_one, mul_one]

@[simp]
theorem awayTensorEquiv_symm_awayRenameInr (y : Localization.Away d) :
    (awayTensorEquiv c d).symm (awayRenameInr c d y) = 1 ⊗ₜ[R] y := by
  rw [AlgEquiv.symm_apply_eq, awayTensorEquiv_tmul, map_one, one_mul]

/-- **`R[X_σ][1/c] ⊗[R] R[X_τ][1/d]` embeds in `R[X_{σ ⊕ τ}][1/(c₁ d₂)]`** through the two
renamings of the variables. -/
theorem injective_lift_awayRenameInl_awayRenameInr :
    Function.Injective (Algebra.TensorProduct.lift (awayRenameInl c d) (awayRenameInr c d)
      fun _ _ => .all _ _) := by
  rw [← toAlgHom_awayTensorEquiv, AlgEquiv.coe_toAlgHom]
  exact (awayTensorEquiv c d).injective

end MvPolynomial
