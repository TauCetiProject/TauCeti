/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Completion
public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Map
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.CompletedAugmentation
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Frobenius
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# Functoriality of completed Fontaine envelopes

A map carrying one Fontaine kernel into another induces a divided-power morphism
of the completed envelopes. The construction works for arbitrary ideals and agrees
with the principal maps under every pair of presentations. It thus gives the maps
needed for the action of automorphisms of an untilt on crystalline periods.

Frobenius need not preserve a Fontaine kernel. We also complete maps that carry the
source ideal into the larger divided-power ideal of the target envelope. This yields
a Frobenius action commuting with the maps above when the base maps commute.

Maps killing the ideal extend uniquely to the completed envelope when the target is
p-adically complete and p is regular on it. This gives Fontaine's map on `A_cris`.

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

include hφ in
/-- A Frobenius lift carries the input ideal into the PD ideal of its envelope. -/
theorem algebraMap_frobeniusLift_mem_pdIdeal (x : A) (hx : x ∈ I) :
    algebraMap A D (φ x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p I := by
  rw [periodPDEnvelopeOfIdeal.pdIdeal_eq_sup]
  exact Ideal.mem_sup_right (algebraMap_frobeniusLift_mem_span_natCast p I φ hφ hx)

end

namespace Completion

local notation "Dhat" => Completion p I
local notation "Ehat" => Completion p J

/-- Use the canonical integer algebra when completing envelope maps. -/
local instance : Algebra ℤ D := Ring.toIntAlgebra _

/-- Complete a map whose image of the source ideal lands in the target PD ideal. -/
def mapOfMem (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J) :
    Dhat →+* Ehat :=
  (AdicCompletion.mapₐ (f.mapPeriodPDEnvelopeOfIdealOfMem h).toIntAlgHom
    Ideal.span_natCast_le_comap).toRingHom

/-- The extension agrees with the algebraic map on the uncompleted envelope. -/
@[simp]
theorem mapOfMem_of (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J) (x : D) :
    mapOfMem p f h (algebraMap D Dhat x) =
      algebraMap E Ehat (f.mapPeriodPDEnvelopeOfIdealOfMem h x) :=
  AdicCompletion.mapₐ_of (f.mapPeriodPDEnvelopeOfIdealOfMem h).toIntAlgHom
    Ideal.span_natCast_le_comap x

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

/-- Completing a map into the target divided-power ideal gives a continuous map. -/
@[fun_prop]
theorem continuous_mapOfMem (f : A →+* B)
    (h : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J) :
    Continuous (mapOfMem p f h) :=
  (isAdic p I).continuous_of_map_le (isAdic p J) (by simp)

/-- Maps of pairs induce continuous maps on completions. -/
@[fun_prop]
theorem continuous_map (f : A →+* B) (hf : I ≤ J.comap f) : Continuous (map p f hf) :=
  continuous_mapOfMem p f (I := I)
    (fun _ hx ↦ periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal p J (hf hx))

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

section Augmentation

variable {T : Type*} [CommRing T] [IsAdicComplete (span {(p : T)}) T]
  (f : A →+* T) (hf : I ≤ RingHom.ker f) (hp : IsRegular (p : T))

/-- The extension of `f : A →+* T` killing `I` to a map from the completed divided-power
envelope of `I` to the p-adically complete ring `T` with p regular. See `augment_algebraMap`. -/
def augment : Dhat →+* T :=
  letI : Algebra ℤ_[p] T := (f.comp (algebraMap ℤ_[p] A)).toAlgebra
  ((RingHom.id T).augmentPeriodPDEnvelopeCompletion (ξ := 0) rfl hp).comp
    ((presentation p (Ideal.span_singleton_zero (α := T)).symm).toRingHom.comp
      (map p f (J := ⊥) (fun _ hx ↦
        Ideal.mem_comap.mpr (Ideal.mem_bot.mpr (RingHom.mem_ker.mp (hf hx))))))

@[simp]
theorem augment_algebraMap (a : A) : augment p f hf hp (algebraMap A Dhat a) = f a := by
  let : Algebra ℤ_[p] T := (f.comp (algebraMap ℤ_[p] A)).toAlgebra
  simp [augment, IsScalarTower.algebraMap_apply T (periodPDEnvelope p T 0)
    (periodPDEnvelopeCompletion p T 0)]

/-- Augmentation kills every positive divided power of an element of the ideal. -/
@[simp]
theorem augment_algebraMap_inclusion_dp (x : I) {n : ℕ} (hn : n ≠ 0) :
    augment p f hf hp (algebraMap D Dhat (inclusion p I x (periodPDEnvelope.dp p A x n))) = 0 := by
  let : Algebra ℤ_[p] T := (f.comp (algebraMap ℤ_[p] A)).toAlgebra
  have hz (z : (⊥ : Ideal T)) :
      inclusion p ⊥ z (periodPDEnvelope.dp p T z n) = 0 := by
    obtain ⟨z, hz⟩ := z
    obtain rfl := Ideal.mem_bot.mp hz
    simp [hn]
  simp only [augment, RingHom.comp_apply, map_of, RingHom.mapPeriodPDEnvelopeOfIdeal_inclusion,
    RingHom.mapPeriodPDEnvelope_dp, hz, map_zero]

/-- The augmentation vanishes on the image of the augmentation ideal in the completion. -/
theorem augment_algebraMap_eq_zero_of_mem_augmentationIdeal {y : D}
    (hy : y ∈ augmentationIdeal p I) : augment p f hf hp (algebraMap D Dhat y) = 0 := by
  have h : augmentationIdeal p I ≤ RingHom.ker ((augment p f hf hp).comp (algebraMap D Dhat)) :=
    (augmentationIdeal_le_iff p I).mpr fun x _ hn ↦
      RingHom.mem_ker.mpr (augment_algebraMap_inclusion_dp p f hf hp x hn)
  exact RingHom.mem_ker.mp (h hy)

/-- The augmentation is determined by its values on the base ring. -/
theorem augment_unique (g : Dhat →+* T) (hg : ∀ a, g (algebraMap A Dhat a) = f a) :
    g = augment p f hf hp := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p hp.left
  exact fun a ↦ (hg a).trans (augment_algebraMap p f hf hp a).symm

/-- A surjective base map induces a surjective augmentation. -/
theorem augment_surjective (hs : Function.Surjective f) :
    Function.Surjective (augment p f hf hp) := by
  intro t
  obtain ⟨a, rfl⟩ := hs t
  exact ⟨algebraMap A Dhat a, augment_algebraMap p f hf hp a⟩

/-- The augmentation agrees with the principal augmentation in every presentation. -/
theorem augment_presentation {ξ : A} (h : I = span {ξ}) (x : Dhat) :
    f.augmentPeriodPDEnvelopeCompletion
      (RingHom.mem_ker.mp (hf (I.span_singleton_le_iff_mem.mp h.ge))) hp (presentation p h x) =
        augment p f hf hp x := by
  refine RingHom.congr_fun (f := (f.augmentPeriodPDEnvelopeCompletion
    (RingHom.mem_ker.mp (hf (I.span_singleton_le_iff_mem.mp h.ge))) hp).comp
      (presentation p h).toRingHom) (g := augment p f hf hp) ?_ x
  apply augment_unique
  simp [IsScalarTower.algebraMap_apply A (periodPDEnvelope p A ξ)
    (periodPDEnvelopeCompletion p A ξ)]

/-- Augmentation is natural in a commuting square of maps of pairs. -/
theorem augment_map {U : Type*} [CommRing U] [IsAdicComplete (span {(p : U)}) U]
    (g : B →+* U) (hg : J ≤ RingHom.ker g) (hq : IsRegular (p : U))
    (u : A →+* B) (hu : I ≤ J.comap u) (v : T →+* U) (h : g.comp u = v.comp f) (x : Dhat) :
    augment p g hg hq (map p u hu x) = v (augment p f hf hp x) := by
  have he : (augment p g hg hq).comp (map p u hu) = v.comp (augment p f hf hp) := by
    apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p hq.left
    simpa only [RingHom.comp_apply, map_algebraMap, augment_algebraMap] using
      fun a ↦ RingHom.congr_fun h a
  exact RingHom.congr_fun he x

/-- For a surjection with principal kernel, the completed augmentation has kernel
the closure of the extended augmentation ideal. -/
theorem ker_augment (hs : Function.Surjective f) (hker : RingHom.ker f = I)
    {ξ : A} (h : I = span {ξ}) :
    RingHom.ker (augment p f hker.ge hp) =
      ((augmentationIdeal p I).map (algebraMap D Dhat)).topologicalClosure := by
  let e : Dhat ≃ₜ periodPDEnvelopeCompletion p A ξ :=
    ⟨(presentation p h).toEquiv, continuous_presentation p h, continuous_presentation_symm p h⟩
  let u := (periodPDEnvelopeOfIdeal.presentation p h).toRingHom
  have he : (presentation p h).toRingHom.comp (algebraMap D Dhat) =
      (algebraMap (periodPDEnvelope p A ξ) (periodPDEnvelopeCompletion p A ξ)).comp u :=
    RingHom.ext (presentation_algebraMap p h)
  have hm : (((augmentationIdeal p I).map (algebraMap D Dhat)).map (presentation p h).toRingHom) =
      (periodPDEnvelope.xiIdeal p A ξ).map
        (algebraMap (periodPDEnvelope p A ξ) (periodPDEnvelopeCompletion p A ξ)) := by
    rw [Ideal.map_map, he, ← Ideal.map_map, ← map_presentation_augmentationIdeal p I h]
    rfl
  have hi : e '' (↑((augmentationIdeal p I).map (algebraMap D Dhat)) : Set Dhat) =
      ↑((periodPDEnvelope.xiIdeal p A ξ).map
        (algebraMap (periodPDEnvelope p A ξ) (periodPDEnvelopeCompletion p A ξ))) := by
    rw [← hm]
    exact (Ideal.map_eq_image_of_surjective (presentation p h).toRingHom
      (presentation p h).surjective).symm
  ext x
  rw [RingHom.mem_ker, ← augment_presentation p f hker.ge hp h, ← RingHom.mem_ker,
    f.ker_augmentPeriodPDEnvelopeCompletion _ hp hs (hker.trans h)]
  -- Membership in an ideal closure reduces to closure of the underlying additive submonoid.
  -- Spell out the ideal carriers so the image equality above rewrites directly.
  change e x ∈ closure (↑((periodPDEnvelope.xiIdeal p A ξ).map
    (algebraMap (periodPDEnvelope p A ξ) (periodPDEnvelopeCompletion p A ξ))) : Set _) ↔
    x ∈ closure (↑((augmentationIdeal p I).map (algebraMap D Dhat)) : Set _)
  rw [← hi, ← e.image_closure, e.injective.mem_set_image]

end Augmentation

/-- The map induced by a map of pairs preserves the completed divided powers. -/
theorem isDPMorphism_map (f : A →+* B) (hf : I ≤ J.comap f) :
    IsDPMorphism (dividedPowers p I) (dividedPowers p J) (map p f hf) :=
  isDPMorphism_mapOfMem p f (I := I)
    (fun _ hx ↦ periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal p J (hf hx))

/-- The identity on the base induces the identity on the completed envelope. -/
@[simp]
theorem mapOfMem_id
    (h : ∀ x ∈ I, algebraMap A D (RingHom.id A x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p I) :
    mapOfMem p (RingHom.id A) (I := I) (J := I) h = RingHom.id Dhat := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p (isSMulRegular_natCast p I)
  simp

@[simp]
theorem map_id :
    map p (RingHom.id A) (I := I) (J := I) (by simp) = RingHom.id Dhat := by
  rw [map, mapOfMem_id]

/-- Maps carrying the source ideal into the target PD ideal compose after completion. -/
theorem mapOfMem_comp (f : A →+* B) (g : B →+* C)
    (hf : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J)
    (hg : ∀ y ∈ J, algebraMap C (periodPDEnvelopeOfIdeal p K) (g y) ∈
      periodPDEnvelopeOfIdeal.pdIdeal p K) :
    mapOfMem p (g.comp f) (I := I) (J := K) (fun x hx ↦ by
      rw [RingHom.comp_apply, ← g.mapPeriodPDEnvelopeOfIdealOfMem_algebraMap hg]
      exact (g.isDPMorphism_mapPeriodPDEnvelopeOfIdealOfMem hg).ideal_comp
        (Ideal.mem_map_of_mem _ (hf x hx))) =
      (mapOfMem p g hg).comp (mapOfMem p f hf) := by
  apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p (isSMulRegular_natCast p K)
  simp

/-- The map on completed envelopes respects composition of maps of pairs. -/
theorem map_comp (f : A →+* B) (g : B →+* C) (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) :
    map p (g.comp f) (I := I) (J := K)
        (by rw [← Ideal.comap_comap]; exact hf.trans (Ideal.comap_mono hg)) =
      (map p g hg).comp (map p f hf) :=
  mapOfMem_comp p f g (I := I) (J := J) (K := K)
    (fun _ hx ↦ periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal p J (hf hx))
    (fun _ hy ↦ periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal p K (hg hy))

/-- Principal presentations identify the completed map with the completion of the
principal envelope map, even when the base map only lands in the PD ideal on `I`. -/
theorem presentation_mapOfMem (f : A →+* B)
    (hf : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J)
    {ξ : A} {η : B} (hI : I = span {ξ}) (hJ : J = span {η}) :
    let F := f.mapPeriodPDEnvelopeOfMem (p := p) (ξ := ξ) (η := η) (by
      rw [← (periodPDEnvelopeOfIdeal.presentation p hJ).commutes]
      exact (periodPDEnvelopeOfIdeal.isDPMorphism_presentation p J hJ).ideal_comp
        (Ideal.mem_map_of_mem _ (hf ξ (I.span_singleton_le_iff_mem.mp hI.ge))))
    (presentation p hJ).toRingHom.comp (mapOfMem p f hf) =
      F.mapPeriodPDEnvelopeCompletion.comp (presentation p hI).toRingHom := by
  intro F
  apply AdicCompletion.ringHom_ext (J := span {(p : periodPDEnvelopeCompletion p B η)})
    (Submodule.fg_span_singleton _)
  · simp
  · simp
  refine RingHom.ext fun y ↦ ?_
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    mapOfMem_of, presentation_algebraMap, RingHom.mapPeriodPDEnvelopeCompletion_of]
  apply congrArg (algebraMap _ _)
  apply Subtype.ext
  simp only [coe_presentation, RingHom.coe_mapPeriodPDEnvelopeOfIdealOfMem,
    RingHom.coe_mapPeriodPDEnvelopeOfMem, F]

/-- Any choices of generators identify the completed map with the corresponding
map of completed principal envelopes. -/
theorem presentation_map (f : A →+* B) (hf : I ≤ J.comap f)
    {ξ : A} {η : B} (hI : I = span {ξ}) (hJ : J = span {η}) (x : Dhat) :
    let F := f.mapPeriodPDEnvelope (p := p) (ξ := ξ) (η := η)
      (mem_span_singleton.mp (hJ ▸ (hf (I.span_singleton_le_iff_mem.mp hI.ge) : f ξ ∈ J)))
    presentation p hJ (map p f hf x) =
      F.mapPeriodPDEnvelopeCompletion (presentation p hI x) := by
  intro F
  have he := presentation_mapOfMem p f (I := I) (J := J)
    (fun _ hx ↦ periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal p J (hf hx)) hI hJ
  refine (RingHom.congr_fun he x).trans ?_
  apply congrArg (fun g ↦ RingHom.mapPeriodPDEnvelopeCompletion g (presentation p hI x))
  apply periodPDEnvelope.ringHom_ext p A ξ (Subalgebra.isSMulRegular_factorial_localizationAway p _)
  simp [F]

section Frobenius

variable (I) (φ : A →+* A) (hφ : DeltaRing.IsFrobeniusLift p φ)

/-- A Frobenius lift extends to the completed envelope for every ideal, even if the
ideal itself is not stable under the lift. -/
def frobeniusLift : Dhat →+* Dhat :=
  mapOfMem p φ (algebraMap_frobeniusLift_mem_pdIdeal p I φ hφ)

/-- The completed Frobenius lift is continuous for the `p`-adic topology. -/
@[fun_prop]
theorem continuous_frobeniusLift : Continuous (frobeniusLift p I φ hφ) :=
  continuous_mapOfMem p φ (algebraMap_frobeniusLift_mem_pdIdeal p I φ hφ)

/-- The completed lift agrees with the induced map on the algebraic envelope. -/
@[simp]
theorem frobeniusLift_of (x : D) :
    frobeniusLift p I φ hφ (algebraMap D Dhat x) =
      algebraMap D Dhat (φ.mapPeriodPDEnvelopeOfIdealOfMem
        (algebraMap_frobeniusLift_mem_pdIdeal p I φ hφ) x) :=
  mapOfMem_of p φ (algebraMap_frobeniusLift_mem_pdIdeal p I φ hφ) x

@[simp]
theorem frobeniusLift_algebraMap (a : A) :
    frobeniusLift p I φ hφ (algebraMap A Dhat a) = algebraMap A Dhat (φ a) := by
  rw [frobeniusLift, mapOfMem_algebraMap]

/-- The completed Frobenius lift preserves divided powers. -/
theorem isDPMorphism_frobeniusLift :
    IsDPMorphism (dividedPowers p I) (dividedPowers p I) (frobeniusLift p I φ hφ) := by
  exact isDPMorphism_mapOfMem p φ _

/-- If a base map intertwines two Frobenius lifts and carries `I` into the target PD ideal,
its extension to completed envelopes intertwines the completed lifts. -/
theorem frobeniusLift_mapOfMem (ψ : B →+* B) (hψ : DeltaRing.IsFrobeniusLift p ψ)
    (f : A →+* B) (hf : ∀ x ∈ I, algebraMap B E (f x) ∈ periodPDEnvelopeOfIdeal.pdIdeal p J)
    (hcomm : ψ.comp f = f.comp φ) (x : Dhat) :
    frobeniusLift p J ψ hψ (mapOfMem p f hf x) = mapOfMem p f hf (frobeniusLift p I φ hφ x) := by
  have he : (frobeniusLift p J ψ hψ).comp (mapOfMem p f hf) =
      (mapOfMem p f hf).comp (frobeniusLift p I φ hφ) := by
    apply Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway D p
      (isSMulRegular_natCast p J)
    intro a
    simpa using congrArg (algebraMap B Ehat) (RingHom.congr_fun hcomm a)
  exact RingHom.congr_fun he x

/-- A map of pairs intertwining two Frobenius lifts still intertwines them after
passing to completed envelopes. -/
theorem frobeniusLift_map (ψ : B →+* B) (hψ : DeltaRing.IsFrobeniusLift p ψ)
    (f : A →+* B) (hf : I ≤ J.comap f) (hcomm : ψ.comp f = f.comp φ) (x : Dhat) :
    frobeniusLift p J ψ hψ (map p f hf x) = map p f hf (frobeniusLift p I φ hφ x) :=
  frobeniusLift_mapOfMem p I φ hφ ψ hψ f (J := J)
    (fun _ hx ↦ periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal p J (hf hx)) hcomm x

/-- Every principal presentation identifies the completed lift with the completion
of the Frobenius lift on the principal envelope. -/
theorem presentation_frobeniusLift {ξ : A} (hI : I = span {ξ}) :
    (presentation p hI).toRingHom.comp (frobeniusLift p I φ hφ) =
      (periodPDEnvelope.frobeniusLift p A ξ φ hφ).mapPeriodPDEnvelopeCompletion.comp
        (presentation p hI).toRingHom := by
  rw [frobeniusLift, presentation_mapOfMem p φ _ hI hI]
  congr 2
  apply periodPDEnvelope.ringHom_ext p A ξ (Subalgebra.isSMulRegular_factorial_localizationAway p _)
  simp

end Frobenius

/-- For a principal ideal of a Witt ring, the extension of Witt Frobenius is the
existing Frobenius on every completed principal presentation. -/
theorem presentation_wittFrobenius {S : Type*} [CommRing S]
    [Algebra ℤ_[p] (_root_.WittVector p S)] {L : Ideal (_root_.WittVector p S)}
    {ξ : _root_.WittVector p S} (hL : L = span {ξ}) :
    (presentation p hL).toRingHom.comp (frobeniusLift p L _root_.WittVector.frobenius
      (_root_.WittVector.isFrobeniusLift_frobenius p S)) =
      (periodPDEnvelopeCompletion.wittFrobenius p S ξ).comp (presentation p hL).toRingHom := by
  rw [presentation_frobeniusLift p L _ _ hL]
  congr 1
  apply periodPDEnvelopeCompletion.wittFrobenius_unique
  exact RingHom.mapPeriodPDEnvelopeCompletion_of _

end Completion

end TauCeti.periodPDEnvelopeOfIdeal
