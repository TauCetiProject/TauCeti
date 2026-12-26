/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Functoriality
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.CompletedAugmentation
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra

/-!
# Augmentation of a completed divided-power envelope

A map killing the defining ideal extends to the completed envelope when its target
is p-adically complete and p is regular there. The extension kills the positive
divided powers, agrees with the principal augmentation in each presentation,
and commutes with maps of pairs.

For the crystalline augmentation `θ_cris` obtained when the ideal is the kernel of
Fontaine's map, see J.-M. Fontaine, *Le corps des périodes p-adiques*,
Astérisque 223 (1994), §2.2.
-/

public noncomputable section

open Ideal

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

variable (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] {I : Ideal A} {J : Ideal B}

local notation "D" => periodPDEnvelopeOfIdeal p I
local notation "Dhat" => Completion p I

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

end TauCeti.periodPDEnvelopeOfIdeal.Completion
