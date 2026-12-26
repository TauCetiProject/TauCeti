/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Invariant.Artinian
public import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.RingTheory.Localization.Reduced

/-!
# Normality of invariant rings

If a ring is integrally closed in an algebra with a compatible monoid action, the same
holds for their fixed rings (`TauCeti.FixedPoints.isIntegrallyClosedIn_subring`). When the
ambient algebra is reduced and Artinian, every prime localization of the smaller fixed
ring is an integrally closed domain. This applies in particular to group actions when the
total ring of fractions is Artinian.
-/

public section

open Algebra

namespace TauCeti

namespace FixedPoints

open _root_.FixedPoints

variable (A G : Type*) [CommRing A]

section Monoid

variable [Monoid G] [MulSemiringAction G A]

/-- Integral closedness descends to fixed rings for compatible monoid actions.
Here `j` is the restriction of the algebra map to the two fixed rings. -/
theorem isIntegrallyClosedIn_subring (K : Type*) [CommRing K] [Algebra A K]
    [IsIntegrallyClosedIn A K] [MulSemiringAction G K]
    (hsmul : ∀ (g : G) (a : A), g • algebraMap A K a = algebraMap A K (g • a))
    (j : subring A G →+* subring K G) (hj : ∀ a, (j a : K) = algebraMap A K a) :
    letI := j.toAlgebra
    IsIntegrallyClosedIn (subring A G) (subring K G) := by
  let := j.toAlgebra
  have hinj := IsIntegralClosure.algebraMap_injective A A K
  refine isIntegrallyClosedIn_iff.mpr ⟨fun a b h ↦ Subtype.ext (hinj ?_), fun {x} hx ↦ ?_⟩
  · rw [← hj a, ← hj b]
    exact congrArg Subtype.val h
  · have hx' : IsIntegral A (x : K) :=
      hx.map_of_comp_eq (subring A G).subtype (subring K G).subtype
        (RingHom.ext fun a ↦ (hj a).symm)
    obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hx'
    have hfix : a ∈ subring A G := mem_subring.mpr fun g ↦ hinj (by
      rw [← hsmul, ha, mem_subring.mp x.property g])
    exact ⟨⟨a, hfix⟩, Subtype.ext ((hj _).trans ha)⟩

/-- If the action extends to a reduced Artinian ring in which the original ring is integrally
closed, every prime localization of the fixed ring is an integrally closed domain. -/
theorem forall_isDomain_and_isIntegrallyClosed_subring_of_isIntegrallyClosedIn
    (K : Type*) [CommRing K]
    [Algebra A K] [IsIntegrallyClosedIn A K] [MulSemiringAction G K] [IsArtinianRing K]
    [IsReduced K] (hsmul : ∀ (g : G) (a : A),
      g • algebraMap A K a = algebraMap A K (g • a))
    (p : Ideal (subring A G)) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  let R := subring A G
  let F := subring K G
  let j : R →+* F := ((algebraMap A K).comp R.subtype).codRestrict F fun a ↦
    mem_subring.mpr fun g ↦ by
      rw [RingHom.comp_apply, Subring.subtype_apply, hsmul, mem_subring.mp a.property g]
  let := j.toAlgebra
  have : IsReduced F := isReduced_of_injective F.subtype Subtype.val_injective
  have : IsIntegrallyClosedIn R F := isIntegrallyClosedIn_subring A G K hsmul j fun _ ↦ rfl
  exact ⟨IsIntegrallyClosedIn.isDomain_localization_atPrime F p,
    IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime F p⟩

end Monoid

variable [Group G] [MulSemiringAction G A]

/-- For a reduced integrally closed ring with Artinian total ring of fractions, the prime
localizations of its group invariant ring are integrally closed domains. -/
theorem forall_isDomain_and_isIntegrallyClosed_subring
    [IsArtinianRing (FractionRing A)]
    [IsReduced A] [IsIntegrallyClosed A] (p : Ideal (subring A G)) [p.IsPrime] :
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
