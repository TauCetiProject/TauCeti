/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Basic

/-!
# Divided powers on the crystalline ideal

The completed divided-power ideal in `ACris` comes from the envelope of Fontaine's kernel.
The principal presentation and its inverse, maps of untilts and Witt Frobenius all respect
its divided powers. See Brinon and Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public section

namespace TauCeti.Perfectoid.ACris

open Ideal (span)
open _root_.WittVector (ker_fontaineTheta_le_comap)
open periodPDEnvelopeOfIdeal.Completion
open scoped TauCeti.Perfectoid.ACris

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  {ξ : _root_.WittVector p (PreTilt R p)}

local notation "W" A => _root_.WittVector p (PreTilt A p)
local notation "fontaineKernel" A => (RingHom.ker (_root_.WittVector.fontaineTheta A p))

/-- The principal presentation preserves the completed divided powers. -/
theorem isDPMorphism_presentation (hξ : (fontaineKernel R) = span {ξ}) :
    DividedPowers.IsDPMorphism (dividedPowers p (fontaineKernel R))
      (periodPDEnvelopeCompletion.dividedPowers p (W R) ξ)
      (presentation p hξ : ACris p R →+* ACris.Principal p ξ) := by
  rw [presentation_def]
  exact periodPDEnvelopeOfIdeal.Completion.isDPMorphism_presentation p hξ

/-- The inverse principal presentation preserves the completed divided powers. -/
theorem isDPMorphism_presentation_symm (hξ : (fontaineKernel R) = span {ξ}) :
    DividedPowers.IsDPMorphism (periodPDEnvelopeCompletion.dividedPowers p (W R) ξ)
      (dividedPowers p (fontaineKernel R))
      ((presentation p hξ).symm : ACris.Principal p ξ →+* ACris p R) := by
  rw [presentation_def]
  exact periodPDEnvelopeOfIdeal.Completion.isDPMorphism_presentation_symm p hξ

/-- Maps of untilts induce maps preserving the completed divided powers. -/
theorem isDPMorphism_map (f : R →+* S) :
    DividedPowers.IsDPMorphism (dividedPowers p (fontaineKernel R))
      (dividedPowers p (fontaineKernel S)) (map p f) := by
  rw [map_def]
  exact periodPDEnvelopeOfIdeal.Completion.isDPMorphism_map p _
    (ker_fontaineTheta_le_comap (p := p) f)

/-- Witt Frobenius preserves the completed divided powers. -/
theorem isDPMorphism_wittFrobenius :
    DividedPowers.IsDPMorphism (dividedPowers p (fontaineKernel R))
      (dividedPowers p (fontaineKernel R)) (wittFrobenius p) := by
  rw [wittFrobenius_def]
  exact isDPMorphism_frobeniusLift p _ _
    (_root_.WittVector.isFrobeniusLift_frobenius p (PreTilt R p))

end TauCeti.Perfectoid.ACris
