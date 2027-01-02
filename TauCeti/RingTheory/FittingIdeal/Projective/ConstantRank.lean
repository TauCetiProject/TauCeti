/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Projective.Basic

/-!
# The constant-rank criterion for projectivity

Two consecutive Fitting ideals detect projectivity of a specified constant rank.
In rank zero only the zeroth ideal is needed.
-/

public section

open Module

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A finitely presented module is projective of constant rank `r` exactly when its `r`-th
Fitting ideal is the unit ideal and, for `r > 0`, the preceding Fitting ideal is zero. -/
theorem fittingIdeal_eq_top_and_pred_eq_bot_iff [Module.FinitePresentation R M] (r : ℕ) :
    fittingIdeal R M r = ⊤ ∧ (0 < r → fittingIdeal R M (r - 1) = ⊥) ↔
      Module.Projective R M ∧ ∀ p, rankAtStalk (R := R) M p = r := by
  constructor
  · rintro ⟨hu, hl⟩
    have hp : Module.Projective R M := by
      rw [projective_iff_forall_isIdempotentElem_fittingIdeal]
      intro k
      rcases lt_or_ge k r with hk | hk
      · have hz : fittingIdeal R M k = ⊥ := eq_bot_iff.mpr <|
          (fittingIdeal_monotone (R := R) (M := M) (show k ≤ r - 1 by omega)).trans
            (hl (by omega)).le
        simp [hz, IsIdempotentElem]
      · have ht : fittingIdeal R M k = ⊤ := top_le_iff.mp <|
          hu.ge.trans (fittingIdeal_monotone (R := R) (M := M) hk)
        simp [ht, IsIdempotentElem]
    refine ⟨hp, fun p ↦ le_antisymm ((fittingIdeal_eq_top_iff_forall_rankAtStalk_le.1 hu) p) ?_⟩
    rcases r with _ | r
    · exact Nat.zero_le _
    · exact (fittingIdeal_eq_bot_iff_forall_lt_rankAtStalk.1 (hl (Nat.succ_pos _))) p
  · rintro ⟨hp, hr⟩
    refine ⟨fittingIdeal_eq_top_iff_forall_rankAtStalk_le.2 (fun p ↦ (hr p).le), fun hpos ↦ ?_⟩
    exact fittingIdeal_eq_bot_iff_forall_lt_rankAtStalk.2 fun p ↦ (hr p).symm ▸ (by omega)

end TauCeti
