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
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Quotients of a localization at a prime

Localization at a prime commutes with quotients: for an ideal `I` of `R` and a prime `Q` of `R ⧸ I`
lying over the prime `p` of `R`, the local ring `(R ⧸ I)_Q` is `R_p ⧸ I R_p`.

For a commutative ring and a maximal ideal, localisation identifies the quotient by a prime power
with the quotient by the corresponding maximal-ideal power. These results describe scalar actions
on such quotients and the associated tensor product comparison.

## Main declarations

* `IsLocalization.AtPrime.quotient`: if `S` is a localization of `R` at `p`, then `S ⧸ I S` is a
  localization of `R ⧸ I` at `Q`.
* `Localization.AtPrime.quotientEquiv`: the isomorphism `(R ⧸ I)_Q ≃ R_p ⧸ I R_p`.
* `Localization.AtPrime.exists_quotient_algEquiv_of_isLocalization` compares local rings
  of quotients that become isomorphic after localization.
* `Ideal.exists_smul_eq_atPrime`: modulo a maximal-ideal power, every localisation scalar acts as
  a scalar from the original ring.
* `Ideal.quotientTensorEquivAtPrime`: base change to the prime-power quotient agrees with
  reduction of the localised module modulo the maximal-ideal power.
-/

public section

open scoped TensorProduct
open Function IsLocalRing TensorProduct

section Quotient

variable {R : Type*} [CommRing R]

/-- Localization at a prime commutes with quotients: if `S` is a localization of `R` at `p` and `Q`
is a prime of `R ⧸ I` lying over `p`, then `S ⧸ I S` is a localization of `R ⧸ I` at `Q`. -/
theorem IsLocalization.AtPrime.quotient (S : Type*) [CommRing S] [Algebra R S] (I p : Ideal R)
    [p.IsPrime] [IsLocalization.AtPrime S p] (Q : Ideal (R ⧸ I)) [Q.IsPrime] [Q.LiesOver p] :
    IsLocalization.AtPrime (S ⧸ I.map (algebraMap R S)) Q := by
  rw [IsLocalization.AtPrime,
    ← Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective Q p Ideal.Quotient.mk_surjective]
  infer_instance

namespace Localization.AtPrime

variable (I p : Ideal R) [p.IsPrime] (Q : Ideal (R ⧸ I)) [Q.IsPrime] [Q.LiesOver p]

/-- The local ring of `R ⧸ I` at a prime `Q` lying over `p` is the quotient `R_p ⧸ I R_p`. -/
noncomputable def quotientEquiv :
    Localization.AtPrime Q ≃ₐ[R ⧸ I]
      Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)) :=
  have := IsLocalization.AtPrime.quotient (Localization.AtPrime p) I p Q
  IsLocalization.algEquiv Q.primeCompl _ _

/-- `quotientEquiv` is compatible with the maps from `R`. -/
@[simp]
theorem quotientEquiv_algebraMap (r : R) :
    quotientEquiv I p Q (algebraMap R _ r) = algebraMap R _ r :=
  ((quotientEquiv I p Q).restrictScalars R).commutes r

/-- The inverse of `quotientEquiv` is compatible with the maps from `R`. -/
@[simp]
theorem quotientEquiv_symm_algebraMap (r : R) :
    (quotientEquiv I p Q).symm (algebraMap R _ r) = algebraMap R _ r :=
  ((quotientEquiv I p Q).symm.restrictScalars R).commutes r

/-- If two quotients become isomorphic over `R` after inverting `M`, every local ring of
the first quotient at a prime avoiding `M` is a local ring of the second quotient over `R`. -/
theorem exists_quotient_algEquiv_of_isLocalization
    {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (I J : Ideal A) (x : PrimeSpectrum (A ⧸ I)) (hx : Disjoint (M : Set A) (x.asIdeal.under A))
    (e : (B ⧸ J.map (algebraMap A B)) ≃ₐ[R] B ⧸ I.map (algebraMap A B)) :
    ∃ y : PrimeSpectrum (A ⧸ J),
      Nonempty (Localization.AtPrime x.asIdeal ≃ₐ[R] Localization.AtPrime y.asIdeal) := by
  let N (K : Ideal A) := Algebra.algebraMapSubmonoid (A ⧸ K) M
  let S (K : Ideal A) := B ⧸ K.map (algebraMap A B)
  have hd : Disjoint (N I : Set (A ⧸ I)) x.asIdeal := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ h
    exact Set.disjoint_left.mp hx ha h
  obtain ⟨P, hP⟩ := (IsLocalization.primeSpectrumOrderIso (N I) (S I)).surjective ⟨x, hd⟩
  have h : IsLocalization.AtPrime (Localization.AtPrime P.asIdeal) x.asIdeal := by
    have hPx : ((IsLocalization.primeSpectrumOrderIso (N I) (S I)) P).val = x :=
      congrArg Subtype.val hP
    rw [← hPx]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (N I) _ P.asIdeal
  let Q := P.asIdeal.comap e.toRingHom
  let y : PrimeSpectrum (A ⧸ J) := ⟨Q.under (A ⧸ J), inferInstance⟩
  have : IsLocalization.AtPrime (Localization.AtPrime Q) y.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (N J) _ Q
  let f := IsLocalization.algEquiv x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal)
    (Localization.AtPrime P.asIdeal)
  let g := IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime Q)
    (Localization.AtPrime y.asIdeal)
  exact ⟨y, ⟨((f.restrictScalars A).restrictScalars R).trans <|
    (Localization.localAlgEquiv Q P.asIdeal e rfl).symm.trans <|
      (g.restrictScalars A).restrictScalars R⟩⟩

end Localization.AtPrime

end Quotient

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
