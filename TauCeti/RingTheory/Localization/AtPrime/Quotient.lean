/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal

/-!
# Localizations at primes of quotients

Localization at a prime commutes with quotients: for an ideal `J` of a commutative ring `R`, a
prime ideal `Q` of `R ⧸ J`, and a localization `S` of `R` at the preimage of `Q` in `R`, the
quotient `S ⧸ J S` is a localization of `R ⧸ J` at `Q`.

For a commutative ring and a maximal ideal, localisation also identifies the quotient by a prime
power with the quotient by the corresponding maximal-ideal power, describing scalar actions on such
quotients and the associated tensor product comparison.

## Main declarations

* `Ideal.isLocalization_atPrime_comap`: if `Q` is a prime ideal of `R ⧸ J` lying over `P`, then
  any localization of `R` at `P` is a localization at `Q.comap (Ideal.Quotient.mk J)`.
* `Ideal.isLocalization_atPrime_quotient`: `S ⧸ J S` is a localization of `R ⧸ J` at `Q`.
* `Ideal.exists_smul_eq_atPrime`: modulo a maximal-ideal power, every localisation scalar acts as
  a scalar from the original ring.
* `Ideal.quotientTensorEquivAtPrime`: base change to the prime-power quotient agrees with
  reduction of the localised module modulo the maximal-ideal power.
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If `Q` is a prime ideal of `R ⧸ J` lying over `P` and `S` is a localization of `R` at `P`,
then `S` is a localization of `R` at `Q.comap (Ideal.Quotient.mk J)`. -/
theorem isLocalization_atPrime_comap {P : Ideal R} [P.IsPrime] [IsLocalization.AtPrime S P]
    {J : Ideal R} (Q : Ideal (R ⧸ J)) [Q.IsPrime]
    (hQ : Q.comap (Ideal.Quotient.mk J) = P) :
    IsLocalization.AtPrime S (Q.comap (Ideal.Quotient.mk J)) := by
  simp only [hQ]; infer_instance

/-- Localization at a prime commutes with quotients: if `Q` is a prime ideal of `R ⧸ J` and `S` is
a localization of `R` at the preimage of `Q`, then `S ⧸ J S` is a localization of `R ⧸ J` at
`Q`. -/
instance isLocalization_atPrime_quotient (J : Ideal R) (Q : Ideal (R ⧸ J)) [Q.IsPrime]
    [IsLocalization.AtPrime S (Q.comap (Ideal.Quotient.mk J))] :
    IsLocalization.AtPrime (S ⧸ J.map (algebraMap R S)) Q := by
  have h := (inferInstance : IsLocalization
    (Algebra.algebraMapSubmonoid (R ⧸ J) (Q.comap (Ideal.Quotient.mk J)).primeCompl)
    (S ⧸ J.map (algebraMap R S)))
  rwa [Algebra.algebraMapSubmonoid, Ideal.Quotient.algebraMap_eq,
    Ideal.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective Q] at h

end Ideal

open scoped TensorProduct
open Function IsLocalRing TensorProduct

/-- Modulo a maximal ideal power, every localisation scalar acts on a module quotient as a
scalar from the original ring. -/
theorem _root_.Ideal.exists_smul_eq_atPrime {R : Type*} [CommRing R] (p : Ideal R) [p.IsMaximal]
    {M : Type*} [AddCommGroup M] [Module R M] [Module (Localization.AtPrime p) M]
    [IsScalarTower R (Localization.AtPrime p) M] (n : ℕ) (s : Localization.AtPrime p) :
    ∃ r : R, ∀ x : M ⧸ (maximalIdeal (Localization.AtPrime p) ^ n •
      (⊤ : Submodule (Localization.AtPrime p) M)), r • x = s • x := by
  let A := Localization.AtPrime p
  obtain ⟨y, hy⟩ :=
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow p A n).surjective (Ideal.Quotient.mk _ s)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk, Ideal.Quotient.eq] at hy
  refine ⟨r, fun x ↦ ?_⟩
  rw [← algebraMap_smul A r, ← sub_eq_zero, ← sub_smul]
  exact Module.isTorsionBySet_quotient_ideal_smul _ _ (x := x) (a := ⟨_, hy⟩)

/-- Reduction of the localized module modulo a maximal ideal power agrees with base
change of the original module to the corresponding prime-power quotient. -/
noncomputable def _root_.Ideal.quotientTensorEquivAtPrime {R : Type*} [CommRing R]
    (p : Ideal R) [p.IsMaximal] (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    ((R ⧸ p ^ n) ⊗[R] M) ≃ₗ[R]
      ((Localization.AtPrime p ⊗[R] M) ⧸
        maximalIdeal (Localization.AtPrime p) ^ n •
          (⊤ : Submodule (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] M))) := by
  let A := Localization.AtPrime p
  let B := A ⧸ maximalIdeal A ^ n
  let e : (R ⧸ p ^ n) ≃ₗ[R] B :=
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow p A n).toLinearEquiv
  exact (TensorProduct.congr e (LinearEquiv.refl R M)).trans
    (((AlgebraTensorModule.cancelBaseChange R A A B M).symm.trans
      ((TensorProduct.comm A B (A ⊗[R] M)).trans
        (tensorQuotEquivQuotSMul (A ⊗[R] M) (maximalIdeal A ^ n)))).restrictScalars R)

/-- The prime-power base change sends a pure tensor to its class in the local module quotient. -/
@[simp]
theorem _root_.Ideal.quotientTensorEquivAtPrime_tmul {R : Type*} [CommRing R] (p : Ideal R)
    [p.IsMaximal] {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ) (r : R) (m : M) :
    p.quotientTensorEquivAtPrime M n (Ideal.Quotient.mk (p ^ n) r ⊗ₜ[R] m) =
      Submodule.Quotient.mk (algebraMap R (Localization.AtPrime p) r ⊗ₜ[R] m) := by
  simp only [Ideal.quotientTensorEquivAtPrime, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply,
    TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, LinearEquiv.refl_apply,
    IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, comm_tmul, tensorQuotEquivQuotSMul_tmul_mk,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]
