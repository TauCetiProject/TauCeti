/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.SerreCondition.Normal
public import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
public import TauCeti.RingTheory.Localization.Reduced
public import TauCeti.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Normality of finite-group invariants of a normal Noetherian ring

The invariants of a normal Noetherian ring are normal even when the ring has several
components. Its total ring of fractions is reduced Artinian. The integral extension from
the invariants of this total ring to the total ring shows that the former is also reduced
Artinian, and the fixed subring of the original ring is integrally closed in it.
-/

public section

open Algebra

namespace TauCeti

/-- A reduced subring over which an Artinian ring is integral is Artinian. -/
theorem isArtinianRing_of_isIntegral_of_injective (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B] [IsArtinianRing B] [IsReduced A] :
    IsArtinianRing A := by
  classical
  have hsurj := Algebra.IsIntegral.comap_surjective A B
  have : Finite (PrimeSpectrum A) := Finite.of_surjective _ hsurj
  have hmax (p : PrimeSpectrum A) : p.asIdeal.IsMaximal := by
    obtain ⟨q, rfl⟩ := hsurj p
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
      (algebraMap_isIntegral_iff.mpr inferInstance) q.asIdeal
  let _ (p : PrimeSpectrum A) := Ideal.Quotient.field p.asIdeal
  have hI : ⨅ p : PrimeSpectrum A, p.asIdeal = ⊥ := by
    exact (PrimeSpectrum.nilradical_eq_iInf (R := A)).symm.trans
      (nilradical_eq_bot_iff.mpr inferInstance)
  have hss : IsSemisimpleRing (A ⧸ ⨅ p : PrimeSpectrum A, p.asIdeal) :=
    (Ideal.quotientInfRingEquivPiQuotient _ fun p q hpq ↦
      Ideal.isCoprime_of_isMaximal (fun h ↦ hpq (PrimeSpectrum.ext h))).symm.isSemisimpleRing
  rw [hI] at hss
  exact (RingEquiv.quotientBot A).isArtinianRing

namespace FixedPoints

variable (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A]

private theorem normal_fixedPoints_of_isIntegrallyClosedIn {K : Type*} [CommRing K]
    [Algebra A K] [IsIntegrallyClosedIn A K] [MulSemiringAction G K] [IsArtinianRing K]
    [IsReduced K] [Finite G] (hsmul : ∀ (g : G) (a : A),
      g • algebraMap A K a = algebraMap A K (g • a))
    (p : Ideal (_root_.FixedPoints.subring A G)) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  let R := _root_.FixedPoints.subring A G
  let F := _root_.FixedPoints.subring K G
  let j : R →+* F := ((algebraMap A K).comp R.subtype).codRestrict F fun a g ↦ by
    change g • algebraMap A K a.val = algebraMap A K a.val
    rw [hsmul, a.property g]
  let := j.toAlgebra
  let : Algebra R K := ((algebraMap A K).comp R.subtype).toAlgebra
  have : IsScalarTower R A K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R F K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsReduced F := isReduced_of_injective F.subtype Subtype.val_injective
  have : Algebra.IsIntegral F K :=
    Algebra.IsInvariant.isIntegral (_root_.FixedPoints.subring K G) K G
  have : IsArtinianRing F := isArtinianRing_of_isIntegral_of_injective F K
  have : IsIntegrallyClosedIn R F := by
    refine isIntegrallyClosedIn_iff.mpr ⟨fun a b h ↦ Subtype.ext
      (IsIntegralClosure.algebraMap_injective A A K (congrArg Subtype.val h)), fun {x} hx ↦ ?_⟩
    have hx' : IsIntegral A (x : K) := (hx.map (IsScalarTower.toAlgHom R F K)).tower_top
    obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hx'
    refine ⟨⟨a, fun g ↦ IsIntegralClosure.algebraMap_injective A A K ?_⟩, Subtype.ext ha⟩
    rw [← hsmul, ha, x.property g]
  exact ⟨IsIntegrallyClosedIn.isDomain_localization_atPrime F p,
    IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime F p⟩

/-- The prime localizations of a finite-group invariant ring of a normal Noetherian ring
are integrally closed domains, even when the original ring has several components. -/
theorem forall_isDomain_and_isIntegrallyClosed_subring [Finite G] [IsNoetherianRing A]
    [IsReduced A] [IsIntegrallyClosed A] (p : Ideal (_root_.FixedPoints.subring A G)) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  let K := FractionRing A
  have : IsArtinianRing K := IsFractionRing.isArtinianRing_of_isReduced A K
  have : IsReduced K := IsLocalization.isReduced (nonZeroDivisors A) K
  let : MulSemiringAction G K := MulSemiringAction.compHom K
    ((IsFractionRing.ringEquivOfRingEquivHom A K).comp (MulSemiringAction.toRingEquiv G A))
  have hsmul (g : G) (a : A) : g • algebraMap A K a = algebraMap A K (g • a) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (MulSemiringAction.toRingEquiv G A g) a
  exact normal_fixedPoints_of_isIntegrallyClosedIn A G hsmul p

end FixedPoints

end TauCeti
