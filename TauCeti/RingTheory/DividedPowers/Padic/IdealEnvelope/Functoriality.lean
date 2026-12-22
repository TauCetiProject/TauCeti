/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Completion
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Map
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Frobenius
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra
import TauCeti.RingTheory.Ideal.Maps

/-!
# Functoriality of completed Fontaine envelopes

A map carrying one Fontaine kernel into another induces a divided-power morphism
of the completed envelopes. The construction works for arbitrary ideals and agrees
with the principal maps under every pair of presentations. It thus gives the maps
needed for the action of automorphisms of an untilt on crystalline periods.

Frobenius need not preserve a Fontaine kernel. We also complete maps that carry the
source ideal into the larger divided-power ideal of the target envelope. This yields
a Frobenius action commuting with the maps above when the base maps commute.

See J.-M. Fontaine, *Le corps des périodes p-adiques*, §§2.2–2.3, and O. Brinon
and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

open Ideal DividedPowers

namespace TauCeti.periodPDEnvelopeOfIdeal

variable (p : ℕ) [Fact p.Prime]
  {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] [Algebra ℤ_[p] C]
  {I : Ideal A} {J : Ideal B} {K : Ideal C}

local notation "D" => periodPDEnvelopeOfIdeal p I
local notation "E" => periodPDEnvelopeOfIdeal p J

section

variable (I) (φ : A →+* A) (hφ : DeltaRing.IsFrobeniusLift p φ)

include hφ in
/-- Each element of the input ideal maps into the multiples of `p` in the envelope. -/
theorem algebraMap_frobeniusLift_mem_span_natCast {x : A} (hx : x ∈ I) :
    algebraMap A D (φ x) ∈ span {(p : D)} := by
  let i := (inclusion p I ⟨x, hx⟩).toRingHom
  have h := Ideal.mem_map_of_mem i
    (periodPDEnvelope.algebraMap_frobeniusLift_mem_span_natCast p A x φ hφ)
  rw [Ideal.map_span_natCast] at h
  exact (inclusion p I ⟨x, hx⟩).commutes (φ x) ▸ h

end

namespace Completion

local notation "Dhat" => Completion p I
local notation "Ehat" => Completion p J

/-- Complete a map whose image of the source ideal lands in the target PD ideal. -/
def mapOfMem (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J) :
    Dhat →+* Ehat :=
  AdicCompletion.liftOfComplete (J := span {(p : Ehat)})
    ((algebraMap E Ehat).comp (f.mapPeriodPDEnvelopeOfIdealOfMem (I := I) (J := J) h))
    (Ideal.map_span_natCast _ p).le

/-- The extension agrees with the algebraic map on the uncompleted envelope. -/
@[simp]
theorem mapOfMem_of (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J) (x : D) :
    mapOfMem p f h (algebraMap D Dhat x) =
      algebraMap E Ehat (f.mapPeriodPDEnvelopeOfIdealOfMem h x) :=
  AdicCompletion.liftOfComplete_algebraMap (J := span {(p : Ehat)})
    ((algebraMap E Ehat).comp (f.mapPeriodPDEnvelopeOfIdealOfMem (I := I) (J := J) h))
    (Ideal.map_span_natCast _ p).le x

@[simp]
theorem mapOfMem_algebraMap (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J) (a : A) :
    mapOfMem p f h (algebraMap A Dhat a) = algebraMap B Ehat (f a) := by
  rw [IsScalarTower.algebraMap_apply A D Dhat, mapOfMem_of,
    RingHom.mapPeriodPDEnvelopeOfIdealOfMem_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- The extended map preserves the completed divided powers. -/
theorem isDPMorphism_mapOfMem (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J) :
    IsDPMorphism (dividedPowers p I) (dividedPowers p J) (mapOfMem p f h) := by
  apply IsDPMorphism.of_comp _ _ _ (algebraMap D Dhat) _ (pdIdeal_def p I)
    (isDPMorphism_algebraMap_completion p I)
  have he : (mapOfMem p f h).comp (algebraMap D Dhat) =
      (algebraMap E Ehat).comp (f.mapPeriodPDEnvelopeOfIdealOfMem h) :=
    RingHom.ext (mapOfMem_of p f h)
  rw [he]
  exact (isDPMorphism_algebraMap_completion p J).comp _
    (f.isDPMorphism_mapPeriodPDEnvelopeOfIdealOfMem h)

/-- The map of completed envelopes induced by a map of pairs. -/
def map (f : A →+* B) (hf : I ≤ J.comap f) : Dhat →+* Ehat :=
  mapOfMem p f fun _ hx ↦ periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal p J (hf hx)

@[simp]
theorem map_of (f : A →+* B) (hf : I ≤ J.comap f) (x : D) :
    map p f hf (algebraMap D Dhat x) = algebraMap E Ehat (f.mapPeriodPDEnvelopeOfIdeal hf x) := by
  rw [map, mapOfMem_of]
  apply congrArg (algebraMap E Ehat)
  apply Subtype.ext
  simp only [RingHom.coe_mapPeriodPDEnvelopeOfIdealOfMem, RingHom.coe_mapPeriodPDEnvelopeOfIdeal]

@[simp]
theorem map_algebraMap (f : A →+* B) (hf : I ≤ J.comap f) (a : A) :
    map p f hf (algebraMap A Dhat a) = algebraMap B Ehat (f a) := by
  rw [map, mapOfMem_algebraMap]

/-- The map induced by a map of pairs preserves the completed divided powers. -/
theorem isDPMorphism_map (f : A →+* B) (hf : I ≤ J.comap f) :
    IsDPMorphism (dividedPowers p I) (dividedPowers p J) (map p f hf) :=
  isDPMorphism_mapOfMem p f (I := I)
    (fun _ hx ↦ periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal p J (hf hx))

@[simp]
theorem map_id :
    map p (RingHom.id A) (I := I) (J := I) (by simp) = RingHom.id Dhat := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p (isSMulRegular_natCast p I)
  simp

/-- The map on completed envelopes respects composition. -/
theorem map_comp (f : A →+* B) (g : B →+* C) (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) :
    map p (g.comp f) (I := I) (J := K)
        (by rw [← Ideal.comap_comap]; exact hf.trans (Ideal.comap_mono hg)) =
      (map p g hg).comp (map p f hf) := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p (isSMulRegular_natCast p K)
  simp

/-- Any choices of generators identify the completed map with the corresponding
map of completed principal envelopes. -/
theorem presentation_map (f : A →+* B) (hf : I ≤ J.comap f)
    {ξ : A} {η : B} (hI : I = span {ξ}) (hJ : J = span {η}) (x : Dhat) :
    let F := f.mapPeriodPDEnvelope (p := p) (ξ := ξ) (η := η)
      (mem_span_singleton.mp (hJ ▸ (hf (I.span_singleton_le_iff_mem.mp hI.ge) : f ξ ∈ J)))
    presentation p hJ (map p f hf x) =
      F.mapPeriodPDEnvelopeCompletion (presentation p hI x) := by
  intro F
  have he : (presentation p hJ).toRingHom.comp (map p f hf) =
      F.mapPeriodPDEnvelopeCompletion.comp (presentation p hI).toRingHom := by
    apply AdicCompletion.ringHom_ext (J := span {(p : periodPDEnvelopeCompletion p B η)})
      (Submodule.fg_span_singleton _)
    · simp
    · simp
    refine RingHom.ext fun y ↦ ?_
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
      map_of, presentation_algebraMap, RingHom.presentation_mapPeriodPDEnvelopeOfIdeal f hf hI hJ,
      RingHom.mapPeriodPDEnvelopeCompletion_of, F]
  exact RingHom.congr_fun he x

section Frobenius

variable (I) (φ : A →+* A) (hφ : DeltaRing.IsFrobeniusLift p φ)

/-- A Frobenius lift extends to the completed envelope for every ideal, even if the
ideal itself is not stable under the lift. -/
def frobeniusLift : Dhat →+* Dhat :=
  mapOfMem p φ fun _ hx ↦ by
    rw [periodPDEnvelopeOfIdeal.pdIdeal_eq_sup]
    exact Ideal.mem_sup_right (algebraMap_frobeniusLift_mem_span_natCast p I φ hφ hx)

@[simp]
theorem frobeniusLift_algebraMap (a : A) :
    frobeniusLift p I φ hφ (algebraMap A Dhat a) = algebraMap A Dhat (φ a) := by
  rw [frobeniusLift, mapOfMem_algebraMap]

/-- The completed Frobenius lift preserves divided powers. -/
theorem isDPMorphism_frobeniusLift :
    IsDPMorphism (dividedPowers p I) (dividedPowers p I) (frobeniusLift p I φ hφ) := by
  exact isDPMorphism_mapOfMem p φ _

/-- A map of pairs intertwining two Frobenius lifts still intertwines them after
passing to completed envelopes. -/
theorem frobeniusLift_map (ψ : B →+* B) (hψ : DeltaRing.IsFrobeniusLift p ψ)
    (f : A →+* B) (hf : I ≤ J.comap f) (hcomm : ψ.comp f = f.comp φ) (x : Dhat) :
    frobeniusLift p J ψ hψ (map p f hf x) = map p f hf (frobeniusLift p I φ hφ x) := by
  have he : (frobeniusLift p J ψ hψ).comp (map p f hf) =
      (map p f hf).comp (frobeniusLift p I φ hφ) := by
    apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p
      (isSMulRegular_natCast p J)
    intro a
    simpa using congrArg (algebraMap B Ehat) (RingHom.congr_fun hcomm a)
  exact RingHom.congr_fun he x

end Frobenius

/-- For a principal ideal of a Witt ring, the extension of Witt Frobenius is the
existing Frobenius on every completed principal presentation. -/
theorem presentation_wittFrobenius {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
    [Algebra ℤ_[p] (_root_.WittVector p S)] {L : Ideal (_root_.WittVector p S)}
    {ξ : _root_.WittVector p S} (hL : L = span {ξ}) :
    (presentation p hL).toRingHom.comp (frobeniusLift p L _root_.WittVector.frobenius
      (_root_.WittVector.isFrobeniusLift_frobenius p S)) =
      (periodPDEnvelopeCompletion.wittFrobenius p S ξ).comp (presentation p hL).toRingHom := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway
    (periodPDEnvelopeOfIdeal p L) p (periodPDEnvelopeCompletion.isSMulRegular_natCast p _ ξ)
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    frobeniusLift_algebraMap, AlgEquiv.commutes,
    periodPDEnvelopeCompletion.wittFrobenius_algebraMap, implies_true]

end Completion

end TauCeti.periodPDEnvelopeOfIdeal
