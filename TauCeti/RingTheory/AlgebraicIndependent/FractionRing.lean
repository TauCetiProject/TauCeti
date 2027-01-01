/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Localization.Integral
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Fraction fields from algebraically independent families

An algebraically independent family `x : ι → F` in a field `F` over a commutative ring `R` that
generates `F` together with the image of `R` identifies `FractionRing (MvPolynomial ι R)` with `F`.
The transcendence degree of this field over `R` is the cardinality of `ι`.

## Main definitions

* `AlgebraicIndependent.fractionRingAlgEquivOfClosureEqTop`: the canonical `R`-algebra
  equivalence `FractionRing (MvPolynomial ι R) ≃ₐ[R] F` induced by an algebraically independent
  generating family `x : ι → F`.

## Main results

* `TauCeti.isFractionRing_mvPolynomial_aeval_iff`: equipping `F` with polynomial evaluation at `x`
  makes `F` a fraction field of `MvPolynomial ι R` iff `x` is algebraically independent and
  generates `F` together with the image of `R`.
* `AlgebraicIndependent.fractionRingAlgEquivOfClosureEqTop_algebraMap` and
  `AlgebraicIndependent.fractionRingAlgEquivOfClosureEqTop_unique`: evaluation on polynomials and
  uniqueness of the fraction-field equivalence.
* `TauCeti.lift_trdeg_eq_of_isFractionRing_mvPolynomial`: the formula for any variable type.
* `TauCeti.trdeg_eq_natCard_of_isFractionRing_mvPolynomial`: the field of rational
  functions in finitely many variables has transcendence degree the number of variables.
-/

public section

namespace TauCeti

/-- Equipping a field `F` with polynomial evaluation at `x : ι → F` makes `F` the fraction
field of `MvPolynomial ι R` exactly when `x` is algebraically independent over `R` and
generates `F` together with the image of `R`. -/
theorem isFractionRing_mvPolynomial_aeval_iff {R F ι : Type*} [CommRing R] [Field F]
    [Algebra R F] (x : ι → F) :
    letI := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
    IsFractionRing (MvPolynomial ι R) F ↔
      AlgebraicIndependent R x ∧
        Subfield.closure (Set.range (algebraMap R F) ∪ Set.range x) = ⊤ := by
  let := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
  rw [IsFractionRing.iff_injective_and_closure_range, RingHom.algebraMap_toAlgebra]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, subfieldClosure_range_aeval,
    ← algebraicIndependent_iff_injective_aeval]

universe u v w

/-- The transcendence degree of a polynomial fraction field is the cardinality of the variables. -/
theorem lift_trdeg_eq_of_isFractionRing_mvPolynomial (R : Type u) (σ : Type v) {F : Type w}
    [CommRing R] [Field F] [Algebra (MvPolynomial σ R) F] [Algebra R F]
    [IsScalarTower R (MvPolynomial σ R) F] [IsFractionRing (MvPolynomial σ R) F] :
    Cardinal.lift.{max u v} (Algebra.trdeg R F) = Cardinal.lift.{max u w} (Cardinal.mk σ) := by
  have : IsDomain R :=
    ((IsFractionRing.injective (MvPolynomial σ R) F).comp (MvPolynomial.C_injective σ R)).isDomain
      ((algebraMap (MvPolynomial σ R) F).comp MvPolynomial.C)
  have : Algebra.IsAlgebraic (MvPolynomial σ R) F :=
    (IsFractionRing.comap_isAlgebraic_iff (K := F)).mpr inferInstance
  have h := lift_trdeg_eq_of_isAlgebraic_top (R := R) (S := MvPolynomial σ R) (A := F)
  simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_lift] using h.symm

/-- If a field is the field of fractions of the polynomial ring over a commutative ring `R` in
finitely many variables, then its transcendence degree over `R` is the number of variables. -/
theorem trdeg_eq_natCard_of_isFractionRing_mvPolynomial (R σ : Type*) {F : Type*} [CommRing R]
    [Finite σ] [Field F] [Algebra (MvPolynomial σ R) F] [Algebra R F]
    [IsScalarTower R (MvPolynomial σ R) F] [IsFractionRing (MvPolynomial σ R) F] :
    Algebra.trdeg R F = Nat.card σ := by
  have h := lift_trdeg_eq_of_isFractionRing_mvPolynomial R σ (F := F)
  rw [← Nat.cast_card, Cardinal.lift_natCast, Cardinal.lift_eq_natCast_iff] at h
  exact h

end TauCeti

namespace AlgebraicIndependent

private noncomputable def fractionRingAlgEquivWithEvaluation {R F ι : Type*} [CommRing R]
    [Field F] [Algebra R F] {x : ι → F} (hx : AlgebraicIndependent R x)
    (hgen : Subfield.closure (Set.range (algebraMap R F) ∪ Set.range x) = ⊤) :
    {e : FractionRing (MvPolynomial ι R) ≃ₐ[R] F //
      ∀ p : MvPolynomial ι R, e (algebraMap (MvPolynomial ι R) _ p) = MvPolynomial.aeval x p} := by
  letI := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
  letI : IsFractionRing (MvPolynomial ι R) F :=
    (TauCeti.isFractionRing_mvPolynomial_aeval_iff x).mpr ⟨hx, hgen⟩
  letI : IsScalarTower R (MvPolynomial ι R) F :=
    .of_algebraMap_eq fun r ↦ by
      rw [(MvPolynomial.aeval (R := R) x).algebraMap_toAlgebra_apply,
        (MvPolynomial.aeval (R := R) x).commutes]
  let e := IsLocalization.algEquiv (nonZeroDivisors (MvPolynomial ι R))
    (FractionRing (MvPolynomial ι R)) F
  refine ⟨e.restrictScalars R, fun p ↦ ?_⟩
  rw [AlgEquiv.restrictScalars_apply, e.commutes,
    (MvPolynomial.aeval (R := R) x).algebraMap_toAlgebra_apply]

/-- An algebraically independent family in a field that generates the field together with
the image of the coefficients identifies the polynomial fraction field with the ambient
field. -/
noncomputable def fractionRingAlgEquivOfClosureEqTop {R F ι : Type*} [CommRing R]
    [Field F] [Algebra R F] {x : ι → F} (hx : AlgebraicIndependent R x)
    (hgen : Subfield.closure (Set.range (algebraMap R F) ∪ Set.range x) = ⊤) :
    FractionRing (MvPolynomial ι R) ≃ₐ[R] F :=
  (fractionRingAlgEquivWithEvaluation hx hgen).val

/-- The fraction-field comparison evaluates polynomials at the family `x`. -/
@[simp]
theorem fractionRingAlgEquivOfClosureEqTop_algebraMap {R F ι : Type*} [CommRing R]
    [Field F] [Algebra R F] {x : ι → F} (hx : AlgebraicIndependent R x)
    (hgen : Subfield.closure (Set.range (algebraMap R F) ∪ Set.range x) = ⊤)
    (p : MvPolynomial ι R) :
    hx.fractionRingAlgEquivOfClosureEqTop hgen (algebraMap (MvPolynomial ι R) _ p) =
      MvPolynomial.aeval x p :=
  (fractionRingAlgEquivWithEvaluation hx hgen).property p

/-- The fraction-field comparison is the unique `R`-algebra equivalence that evaluates
polynomials at `x`. -/
theorem fractionRingAlgEquivOfClosureEqTop_unique {R F ι : Type*} [CommRing R] [Field F]
    [Algebra R F] {x : ι → F} (hx : AlgebraicIndependent R x)
    (hgen : Subfield.closure (Set.range (algebraMap R F) ∪ Set.range x) = ⊤)
    (e : FractionRing (MvPolynomial ι R) ≃ₐ[R] F)
    (he : ∀ p : MvPolynomial ι R,
      e (algebraMap (MvPolynomial ι R) _ p) = MvPolynomial.aeval x p) :
    e = hx.fractionRingAlgEquivOfClosureEqTop hgen := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial ι R))
  apply AlgHom.ext
  intro p
  exact (he p).trans (hx.fractionRingAlgEquivOfClosureEqTop_algebraMap hgen p).symm

end AlgebraicIndependent
