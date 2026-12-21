/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Untilt

import TauCeti.RingTheory.AdicCompletion.Perfection

/-!
# An integral perfectoid ring mapping to a complete ring

Let `T` be a `p`-adically complete ring. Each distinguished `ξ ∈ ker θ_T` gives an integral
perfectoid ring `W(T♭) ⧸ (ξ)` with a canonical map to `T`. In particular, if `T` is an algebra
over an integral perfectoid ring `R`, one can take for `ξ` the image of a generator of `ker θ_R`.
-/

public section

open Ideal WittVector TauCeti.Perfectoid

namespace PreTilt

/-- A map from the tilt of an integral perfectoid ring induces a map from the ring
to the quotient of the new Witt vectors by the image of the Fontaine generator. -/
theorem exists_map_untiltQuotient {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
    [IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)] {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) (f : PreTilt R p →+* S) :
    ∃ a : R →+* WittVector p S ⧸ span {WittVector.map f ξ},
      a.comp (fontaineTheta R p) = (Ideal.Quotient.mk _).comp (WittVector.map f) := by
  let ψ := (Ideal.Quotient.mk (span {WittVector.map f ξ})).comp (WittVector.map f)
  have hψ : RingHom.ker (fontaineTheta R p) ≤ RingHom.ker ψ := by
    rw [hξ, span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  have hs := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (A := R)
  exact ⟨_, RingHom.liftOfSurjective_comp _ hs ⟨ψ, hψ⟩⟩

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]
  [IsAdicComplete (span {(p : T)}) T] {ξ : WittVector p (PreTilt T p)}
  (hξ : ξ ∈ RingHom.ker (fontaineTheta T p))

/-- Fontaine's map descends to the quotient by any element of its kernel. -/
noncomputable def untiltQuotientMap : (WittVector p (PreTilt T p) ⧸ span {ξ}) →+* T :=
  Ideal.Quotient.lift _ (fontaineTheta T p) fun _ hx ↦
    RingHom.mem_ker.mp ((span_singleton_le_iff_mem _).mpr hξ hx)

/-- The descended map sends the class of a Witt vector to its image under Fontaine's map. -/
@[simp]
theorem untiltQuotientMap_mk (w : WittVector p (PreTilt T p)) :
    untiltQuotientMap hξ (Ideal.Quotient.mk _ w) = fontaineTheta T p w :=
  Ideal.Quotient.lift_mk _ _ _

include hξ in
/-- A distinguished element of Fontaine's kernel defines an integral perfectoid untilt. -/
theorem isIntegralPerfectoid_untiltQuotient (hd : ξ.IsDistinguished) :
    IsIntegralPerfectoid p (WittVector p (PreTilt T p) ⧸ span {ξ}) := by
  -- The zeroth Witt coordinate of `ξ` has vanishing zeroth tilt coordinate, so the tilt is
  -- complete for the ideal it generates.
  have h₀ : coeff 0 (ξ.coeff 0) = 0 := by
    rw [← mk_fontaineTheta, RingHom.mem_ker.mp hξ, map_zero]
  have : IsAdicComplete (span {ξ.coeff 0}) (PreTilt T p) :=
    Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero h₀
  exact hd.isIntegralPerfectoid_quotient

end PreTilt
