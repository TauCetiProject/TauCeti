/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Recursion

/-!
# Heredity chains in commutative local rings

Every proper ideal of a commutative local ring lies in its Jacobson radical.
By `TwoSidedIdeal.IsLeftHeredity.eq_bot_of_le_jacobson`, such an ideal can be
a heredity ideal only if it vanishes. Thus a full chain must start by taking
the whole ring, and `TwoSidedIdeal.isLeftHeredity_top_iff` detects when this works.
-/

public section

namespace TauCeti

open IsLocalRing TwoSidedIdeal

/-- A commutative local ring admits a full heredity chain exactly when it is a field. -/
theorem hasHeredityChain_iff_isField_of_isLocalRing (A : Type*) [CommRing A] [IsLocalRing A] :
    HasHeredityChain A ↔ IsField A := by
  rw [isField_iff_maximalIdeal_eq, ← ringJacobson_eq_maximalIdeal,
    ← isLeftHeredity_top_iff, hasHeredityChain_iff_exists_isLeftHeredity]
  constructor
  · rintro ⟨I, hI, h, -⟩
    have htop : I = ⊤ := by
      by_contra hn
      apply hI
      apply h.eq_bot_of_le_jacobson
      rw [ringJacobson_eq_maximalIdeal]
      exact le_maximalIdeal (asIdeal_eq_top.not.mpr hn)
    exact htop ▸ h
  · intro h
    have : Subsingleton (A ⧸ (⊤ : TwoSidedIdeal A)) :=
      TwoSidedIdeal.Quotient.subsingleton_iff.mpr rfl
    exact ⟨⊤, top_ne_bot, h, HasHeredityChain.of_subsingleton⟩

end TauCeti
