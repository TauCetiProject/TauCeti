/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Invariant.Basic
public import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.RingTheory.Artinian.Integral
import TauCeti.RingTheory.Localization.Reduced

/-!
# Normality of finite-group invariants

If a ring is integrally closed in a reduced Artinian ring with a compatible action,
the same holds for their fixed rings. This applies in particular when the ambient ring
is the total ring of fractions and is Artinian.
-/

public section

open Algebra

namespace TauCeti

namespace FixedPoints

variable (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A]

/-- If the action extends to a reduced Artinian ring in which the original ring is integrally
closed, every prime localization of the fixed ring is an integrally closed domain. -/
theorem forall_isDomain_and_isIntegrallyClosed_subring_of_isIntegrallyClosedIn
    (K : Type*) [CommRing K]
    [Algebra A K] [IsIntegrallyClosedIn A K] [MulSemiringAction G K] [IsArtinianRing K]
    [IsReduced K] [Finite G] (hsmul : ∀ (g : G) (a : A),
      g • algebraMap A K a = algebraMap A K (g • a))
    (p : Ideal (_root_.FixedPoints.subring A G)) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  let R := _root_.FixedPoints.subring A G
  let F := _root_.FixedPoints.subring K G
  let j : R →+* F := ((algebraMap A K).comp R.subtype).codRestrict F fun a ↦
    _root_.FixedPoints.mem_subring.mpr fun g ↦ by
      rw [RingHom.comp_apply, Subring.subtype_apply, hsmul,
        _root_.FixedPoints.mem_subring.mp a.property g]
  let := j.toAlgebra
  let : Algebra R K := ((algebraMap A K).comp R.subtype).toAlgebra
  have : IsScalarTower R A K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R F K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsReduced F := isReduced_of_injective F.subtype Subtype.val_injective
  have : Algebra.IsIntegral F K :=
    Algebra.IsInvariant.isIntegral (_root_.FixedPoints.subring K G) K G
  have : IsArtinianRing F := isArtinianRing_of_isIntegral_of_faithfulSMul F K
  have : IsIntegrallyClosedIn R F := by
    refine isIntegrallyClosedIn_iff.mpr ⟨fun a b h ↦ Subtype.ext
      (IsIntegralClosure.algebraMap_injective A A K (congrArg Subtype.val h)), fun {x} hx ↦ ?_⟩
    have hx' : IsIntegral A (x : K) := (hx.map (IsScalarTower.toAlgHom R F K)).tower_top
    obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hx'
    refine ⟨⟨a, _root_.FixedPoints.mem_subring.mpr fun g ↦
      IsIntegralClosure.algebraMap_injective A A K ?_⟩, Subtype.ext ha⟩
    rw [← hsmul, ha, _root_.FixedPoints.mem_subring.mp x.property g]
  exact ⟨IsIntegrallyClosedIn.isDomain_localization_atPrime F p,
    IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime F p⟩

/-- For a reduced integrally closed ring with Artinian total ring of fractions, the prime
localizations of its finite-group invariant ring are integrally closed domains. -/
theorem forall_isDomain_and_isIntegrallyClosed_subring [Finite G]
    [IsArtinianRing (FractionRing A)]
    [IsReduced A] [IsIntegrallyClosed A] (p : Ideal (_root_.FixedPoints.subring A G)) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  let K := FractionRing A
  have : IsReduced K := IsLocalization.isReduced (nonZeroDivisors A) K
  let : MulSemiringAction G K := MulSemiringAction.compHom K
    ((IsFractionRing.ringEquivOfRingEquivHom A K).comp (MulSemiringAction.toRingEquiv G A))
  have hsmul (g : G) (a : A) : g • algebraMap A K a = algebraMap A K (g • a) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (MulSemiringAction.toRingEquiv G A g) a
  exact forall_isDomain_and_isIntegrallyClosed_subring_of_isIntegrallyClosedIn A G K hsmul p

end FixedPoints

end TauCeti
