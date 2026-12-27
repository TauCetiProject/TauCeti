/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ring
public import TauCeti.RingTheory.AdicCompletion.Coefficients.Basic
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Adic coefficients over Jacobson rings

Only the zero ideal can define a coefficient pair over a Jacobson ring. In particular,
a Jacobson ring of characteristic zero such as `ℤ` admits no coefficient pair.
-/

public section

namespace TauCeti

variable {p : ℕ} {R : Type*} [CommRing R] [IsJacobsonRing R] {I : Ideal R}

/-- In a Jacobson ring every adic coefficient pair is discrete. -/
theorem IsAdicCoefficientPair.eq_bot_of_isJacobsonRing (h : IsAdicCoefficientPair p I) :
    I = ⊥ := by
  have := h.isAdicComplete
  obtain ⟨rs, hrs, heq⟩ := h.regular
  refine Ideal.eq_bot_of_le_nilradical_of_isWeaklyRegular ?_ ⟨rs, hrs.toIsWeaklyRegular, heq⟩
  rw [nilradical, Ideal.zero_eq_bot, Ideal.radical_eq_jacobson, Ideal.jacobson_bot]
  exact IsAdicComplete.le_jacobson I

/-- A Jacobson ring of characteristic zero admits no adic coefficient ideal. -/
@[simp]
theorem not_isAdicCoefficientPair_of_isJacobsonRing_of_charZero [CharZero R] :
    ¬ IsAdicCoefficientPair p I := by
  intro h
  exact not_isPrimeToPTorsion_of_charZero
    (isAdicCoefficientPair_bot_iff.mp (h.eq_bot_of_isJacobsonRing ▸ h)).2

end TauCeti
