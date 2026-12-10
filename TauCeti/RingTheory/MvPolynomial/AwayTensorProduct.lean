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
`MvPolynomial.awayRenameInr`). Over an integral domain `R` and for `c ≠ 0`, the induced map from
the tensor square `R[X_σ][1/c] ⊗[R] R[X_σ][1/c]` is injective
(`MvPolynomial.injective_lift_awayRenameInl_awayRenameInr`).

Geometrically, `R[X_σ][1/c]` is the coordinate ring of the open subscheme `D(c)` of affine space,
and this embeds the coordinate ring of `D(c) × D(c)` in a ring containing two independent generic
points of `D(c)`. The proof clears the denominators, which are powers of `c ⊗ c`, and uses the
isomorphism `R[X_σ] ⊗[R] R[X_σ] ≃ R[X_{σ ⊕ σ}]` (`MvPolynomial.tensorEquivSum`).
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

/-- Every element of `R[X_σ][1/c] ⊗ R[X_σ][1/c]` becomes the image of an element of
`R[X_σ] ⊗ R[X_σ]` after multiplication by a power of `c ⊗ c`. -/
private theorem exists_pow_tmul_mul_eq (z : Localization.Away c ⊗[R] Localization.Away c) :
    ∃ (n : ℕ) (w : MvPolynomial σ R ⊗[R] MvPolynomial σ R),
      ((algebraMap _ (Localization.Away c) c ^ n) ⊗ₜ[R]
          (algebraMap _ (Localization.Away c) c ^ n)) * z =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom R _ (Localization.Away c))
          (IsScalarTower.toAlgHom R _ (Localization.Away c)) w := by
  induction z with
  | tmul x y =>
    obtain ⟨m, p, hp⟩ := IsLocalization.Away.surj c x
    obtain ⟨k, r, hr⟩ := IsLocalization.Away.surj c y
    refine ⟨m + k, (c ^ k * p) ⊗ₜ[R] (c ^ m * r), ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.map_tmul]
    simp only [IsScalarTower.coe_toAlgHom', map_mul, map_pow, ← hp, ← hr]
    congr 1 <;> ring
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨n₁, w₁, h₁⟩ := h₁
    obtain ⟨n₂, w₂, h₂⟩ := h₂
    refine ⟨n₁ + n₂, ((c ^ n₂) ⊗ₜ[R] (c ^ n₂)) * w₁ + ((c ^ n₁) ⊗ₜ[R] (c ^ n₁)) * w₂, ?_⟩
    rw [map_add, map_mul, map_mul, ← h₁, ← h₂, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, mul_add, ← mul_assoc, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [IsScalarTower.coe_toAlgHom', map_pow, ← pow_add, add_comm n₂ n₁]

/-- **`R[X_σ][1/c] ⊗[R] R[X_σ][1/c]` embeds in `R[X_{σ ⊕ σ}][1/(c₁ c₂)]`** over an integral domain
`R`, for `c ≠ 0`, through the two renamings of the variables. -/
theorem injective_lift_awayRenameInl_awayRenameInr [IsDomain R] (hc : c ≠ 0) :
    Function.Injective (Algebra.TensorProduct.lift (awayRenameInl c) (awayRenameInr c)
      fun _ _ => .all _ _) := by
  have hc₂ : (rename Sum.inl c * rename Sum.inr c : MvPolynomial (σ ⊕ σ) R) ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).mpr hc)
      ((map_ne_zero_iff _ (rename_injective _ Sum.inr_injective)).mpr hc)
  have hcomp : (Algebra.TensorProduct.lift (awayRenameInl c) (awayRenameInr c)
      fun _ _ => .all _ _).comp (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom R _ (Localization.Away c))
        (IsScalarTower.toAlgHom R _ (Localization.Away c))) =
      (IsScalarTower.toAlgHom R _ _).comp (tensorEquivSum R σ σ R).toAlgHom := by
    ext i <;> simp [awayRenameInl_algebraMap, awayRenameInr_algebraMap]
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, w, hw⟩ := exists_pow_tmul_mul_eq c z
  have hunit : IsUnit ((algebraMap _ (Localization.Away c) c ^ n) ⊗ₜ[R]
      (algebraMap _ (Localization.Away c) c ^ n)) := by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c).pow n
    have hsplit : (algebraMap _ (Localization.Away c) c ^ n) ⊗ₜ[R]
        (algebraMap _ (Localization.Away c) c ^ n) =
          Algebra.TensorProduct.includeLeft (S := R) (algebraMap _ (Localization.Away c) c ^ n) *
            Algebra.TensorProduct.includeRight (algebraMap _ (Localization.Away c) c ^ n) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hsplit]
    exact (h.map _).mul (h.map _)
  have h0 := congrArg (Algebra.TensorProduct.lift (awayRenameInl c) (awayRenameInr c)
    fun _ _ => .all _ _) hw
  rw [map_mul, hz, mul_zero, ← AlgHom.comp_apply, hcomp, AlgHom.comp_apply] at h0
  have hw0 : w = 0 := by
    refine (tensorEquivSum R σ σ R).injective ?_
    rw [map_zero]
    exact IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hc₂) (h0.symm.trans (map_zero _).symm)
  rw [hw0, map_zero] at hw
  exact (hunit.mul_right_eq_zero).mp hw

end MvPolynomial
