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

If a ring is integrally closed in an algebra with a compatible monoid action, then its ring of
invariants is integrally closed in every subring of invariant elements of the algebra
(`TauCeti.isIntegrallyClosedIn_of_forall_smul_eq`), in particular in the fixed ring
(`TauCeti.FixedPoints.isIntegrallyClosedIn_subring`). When the ambient algebra is reduced and
Artinian, every prime localization of the smaller fixed ring is an integrally closed domain. This
applies in particular to group actions when the total ring of fractions is Artinian.
-/

public section

open Algebra

namespace TauCeti

/-- **Integral closedness descends to invariants.** Let a monoid `G` act compatibly on `B` and on a
`B`-algebra `C` in which `B` is integrally closed. If `A` is the ring of invariants of `G` in `B`,
then `A` is integrally closed in every `A`-subalgebra `D` of `C` that `G` fixes pointwise. If `G` is
a group, the hypothesis `hinv` is `Algebra.IsInvariant A B G`. -/
theorem isIntegrallyClosedIn_of_forall_smul_eq {A : Type*} (B C G : Type*) {D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra A B] [Algebra A C] [Algebra A D]
    [Algebra B C] [Algebra D C] [IsScalarTower A B C] [IsScalarTower A D C] [FaithfulSMul A B]
    [FaithfulSMul D C] [Monoid G] [MulSemiringAction G B] [MulSemiringAction G C]
    [SMulDistribClass G B C] [SMulCommClass G D C] [IsIntegrallyClosedIn B C]
    (hinv : ∀ b : B, (∀ g : G, g • b = b) → ∃ a : A, algebraMap A B a = b) :
    IsIntegrallyClosedIn A D := by
  have hBC := IsIntegralClosure.algebraMap_injective B B C
  have hDC := FaithfulSMul.algebraMap_injective D C
  have hcomp (a : A) : algebraMap D C (algebraMap A D a) = algebraMap B C (algebraMap A B a) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine isIntegrallyClosedIn_iff.2 ⟨fun a a' h ↦ ?_, fun {x} hx ↦ ?_⟩
  · refine FaithfulSMul.algebraMap_injective A B (hBC ?_)
    rw [← hcomp, h, hcomp]
  · -- The image of `x` in `C` is integral over `B`, so it lies in `B`, and there it is invariant.
    obtain ⟨b, hb⟩ := IsIntegrallyClosedIn.isIntegral_iff.1
      ((hx.map (IsScalarTower.toAlgHom A D C)).tower_top (A := B))
    rw [IsScalarTower.coe_toAlgHom'] at hb
    obtain ⟨a, rfl⟩ := hinv b fun g ↦ hBC (by rw [algebraMap.smul', hb, smul_algebraMap])
    exact ⟨a, hDC ((hcomp a).trans hb)⟩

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
  have : IsScalarTower (subring A G) (subring K G) K := .of_algebraMap_eq fun a ↦ (hj a).symm
  have : SMulDistribClass G A K :=
    ⟨fun g a x ↦ by rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hsmul]⟩
  have : SMulCommClass G (subring K G) K :=
    ⟨fun g c x ↦ by simp_rw [Subring.smul_def, smul_eq_mul, smul_mul', mem_subring.mp c.property g]⟩
  exact isIntegrallyClosedIn_of_forall_smul_eq A K G fun a ha ↦ ⟨⟨a, mem_subring.mpr ha⟩, rfl⟩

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
