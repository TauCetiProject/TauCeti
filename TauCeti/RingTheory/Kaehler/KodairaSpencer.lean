/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Derivation.Basic

/-!
# The sign of the Kodaira–Spencer cocycle

For lifts of a common base derivation and dual cotangent splittings, the differences
pair with opposite signs (Katz 1972, Proposition 1.2.1.12).
-/

public section

open scoped KaehlerDifferential

namespace Derivation

/-- Pairing the difference of two maps with the first lift gives the negative vertical
difference precisely when the two diagonal pairings agree. For dual splittings both
diagonal pairings vanish. Only the second map needs to be a section. -/
theorem liftKaehlerDifferential_sub_section_iff {k R S N : Type*}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [AddCommGroup N] [Module k N] [Module R N] [Module S N]
    [IsScalarTower k S N] [IsScalarTower R S N]
    (P Q : Derivation k S N) (h : ∀ r : R, P (algebraMap R S r) = Q (algebraMap R S r))
    (φ ψ : Ω[S⁄R] →ₗ[S] Ω[S⁄k])
    (hψ : (KaehlerDifferential.map k R S S).comp ψ = LinearMap.id) :
    P.liftKaehlerDifferential.comp (φ - ψ) = -(P.subRelative Q h).liftKaehlerDifferential ↔
      P.liftKaehlerDifferential.comp φ = Q.liftKaehlerDifferential.comp ψ := by
  have he : (P.subRelative Q h).liftKaehlerDifferential.comp
      (KaehlerDifferential.map k R S S) =
        P.liftKaehlerDifferential - Q.liftKaehlerDifferential := by
    ext s
    simp [KaehlerDifferential.map_D, subRelative_apply]
  have hv := congrArg (fun f : Ω[S⁄k] →ₗ[S] N ↦ f.comp ψ) he
  simp only [LinearMap.sub_comp] at hv
  rw [LinearMap.comp_assoc, hψ, LinearMap.comp_id] at hv
  rw [LinearMap.comp_sub, hv, neg_sub, sub_left_inj]

end Derivation
