/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Augmentation
public import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Principal presentations after inverting `p`

Let `I` be an ideal of a `ℤ_[p]`-algebra `A`. If `ξ` generates `I`, then
`TauCeti.periodPDEnvelopeOfIdeal.Completion.presentation` identifies the completed envelope of `I`
with the completed divided-power envelope of `ξ`. This file inverts `p` in this isomorphism, and
shows that the result is compatible with the maps induced by functoriality, by a Witt vector
Frobenius, and by an augmentation. For Fontaine's kernel `I = ker θ` this presents
`B⁺_cris = A_cris[1/p]`, its functoriality, its Frobenius and its map `θ` through a generator.

## Main definitions

* `TauCeti.periodPDEnvelopeOfIdeal.Completion.localizationAwayPresentation`: the isomorphism of the
  localizations at `p`.

## Main results

* `TauCeti.periodPDEnvelopeOfIdeal.Completion.localizationAwayPresentation_map`,
  `TauCeti.periodPDEnvelopeOfIdeal.Completion.localizationAwayPresentation_wittFrobenius`,
  `TauCeti.periodPDEnvelopeOfIdeal.Completion.localizationAwayPresentation_augment`: compatibility
  with functoriality, also for a change of generator, with Frobenius, and with augmentations.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
-/

public noncomputable section

open Ideal

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

variable (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] {I : Ideal A} {J : Ideal B} {ξ : A} {η : B}

local notation "Dhat" => Completion p I
local notation "Phat" => periodPDEnvelopeCompletion p A ξ

/-- For a generator `ξ` of `I`, the isomorphism obtained by inverting `p` in the presentation of the
completed envelope of `I` as the completed divided-power envelope of `ξ`.

For Fontaine's kernel this serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.1 at
`ece7efb69`: "Existing generator-dependent constructions are retained as presentations, with their
maps and lemmas refactored to the canonical carriers." -/
def localizationAwayPresentation (h : I = span {ξ}) :
    Localization.Away (p : Dhat) ≃ₐ[A] Localization.Away (p : Phat) :=
  IsLocalization.algEquivOfAlgEquiv (M := .powers (p : Dhat)) (T := .powers (p : Phat)) _ _
    (presentation p h) (by rw [Submonoid.map_powers, map_natCast])

@[simp]
theorem localizationAwayPresentation_algebraMap (h : I = span {ξ}) (x : Dhat) :
    localizationAwayPresentation p h (algebraMap Dhat (Localization.Away (p : Dhat)) x) =
      algebraMap Phat (Localization.Away (p : Phat)) (presentation p h x) := by
  rw [localizationAwayPresentation, IsLocalization.algEquivOfAlgEquiv_eq]

@[simp]
theorem localizationAwayPresentation_symm_algebraMap (h : I = span {ξ}) (x : Phat) :
    (localizationAwayPresentation p h).symm (algebraMap Phat (Localization.Away (p : Phat)) x) =
      algebraMap Dhat (Localization.Away (p : Dhat)) ((presentation p h).symm x) := by
  rw [AlgEquiv.symm_apply_eq, localizationAwayPresentation_algebraMap, AlgEquiv.apply_symm_apply]

/-- The localized presentation is the map induced by the presentation on the localizations at
`p`. -/
theorem localizationAwayPresentation_apply (h : I = span {ξ}) (x : Localization.Away (p : Dhat)) :
    localizationAwayPresentation p h x =
      Localization.awayNatCastMap p (presentation p h : Dhat →+* Phat) x := by
  have he : (localizationAwayPresentation p h : _ →+* Localization.Away (p : Phat)) =
      Localization.awayNatCastMap p (presentation p h : Dhat →+* Phat) :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : Dhat)) (RingHom.ext fun y ↦ by simp)
  exact RingHom.congr_fun he x

/-- For generators `ξ` of `I` and `η` of `J`, the localized presentations carry the localization of
the map induced by a map of pairs `(A, I) → (B, J)` to that of the map of principal envelopes. The
generators may differ even if the map of pairs is the identity. -/
theorem localizationAwayPresentation_map (f : A →+* B) (hf : I ≤ J.comap f)
    (hI : I = span {ξ}) (hJ : J = span {η}) (x : Localization.Away (p : Dhat)) :
    localizationAwayPresentation p hJ (Localization.awayNatCastMap p (map p f hf) x) =
      Localization.awayNatCastMap p
        (RingHom.mapPeriodPDEnvelopeCompletion
          (f.mapPeriodPDEnvelope (p := p) (ξ := ξ) (η := η) (mem_span_singleton.mp
            (hJ ▸ (hf (I.span_singleton_le_iff_mem.mp hI.ge) : f ξ ∈ J)))))
        (localizationAwayPresentation p hI x) := by
  simp only [localizationAwayPresentation_apply]
  exact Localization.awayNatCastMap_apply_eq_of_comp_eq p
    (RingHom.ext (presentation_map p f hf hI hJ)) x

/-- For an ideal of a ring of Witt vectors, the localized presentation by a generator carries the
localization of the extended Witt vector Frobenius to that of the Frobenius of the principal
envelope. -/
theorem localizationAwayPresentation_wittFrobenius {S : Type*} [CommRing S]
    [Algebra ℤ_[p] (_root_.WittVector p S)] {L : Ideal (_root_.WittVector p S)}
    {ξ : _root_.WittVector p S} (hL : L = span {ξ}) (x : Localization.Away (p : Completion p L)) :
    localizationAwayPresentation p hL (Localization.awayNatCastMap p
        (frobeniusLift p L _root_.WittVector.frobenius
          (_root_.WittVector.isFrobeniusLift_frobenius p S)) x) =
      Localization.awayNatCastMap p (periodPDEnvelopeCompletion.wittFrobenius p S ξ)
        (localizationAwayPresentation p hL x) := by
  simp only [localizationAwayPresentation_apply]
  exact Localization.awayNatCastMap_apply_eq_of_comp_eq p (presentation_wittFrobenius p hL) x

/-- The localized presentation by a generator is compatible with the localizations of the
augmentations. -/
theorem localizationAwayPresentation_augment {T : Type*} [CommRing T]
    [IsAdicComplete (span {(p : T)}) T] (f : A →+* T) (hf : I ≤ RingHom.ker f)
    (hp : IsRegular (p : T)) (h : I = span {ξ}) (x : Localization.Away (p : Dhat)) :
    Localization.awayNatCastMap p (f.augmentPeriodPDEnvelopeCompletion
        (RingHom.mem_ker.mp (hf (I.span_singleton_le_iff_mem.mp h.ge))) hp)
        (localizationAwayPresentation p h x) =
      Localization.awayNatCastMap p (augment p f hf hp) x := by
  rw [localizationAwayPresentation_apply, ← RingHom.comp_apply, ← Localization.awayNatCastMap_comp]
  congr 2
  exact RingHom.ext (augment_presentation p f hf hp h)

end TauCeti.periodPDEnvelopeOfIdeal.Completion
