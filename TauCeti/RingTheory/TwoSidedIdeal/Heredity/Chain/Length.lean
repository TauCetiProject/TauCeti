/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Quotient
public import TauCeti.RingTheory.TwoSidedIdeal.RadicalQuotient
import TauCeti.RingTheory.TwoSidedIdeal.Idempotent

/-!
# Length and construction of heredity chains

Each heredity step over a semilocal ring adds an isotypic component modulo
the radical. Thus the number of simple classes bounds the length of a series,
even if the radical is not nilpotent.

This gives the termination argument for the construction in V. Dlab and C. M. Ringel,
*Quasi-hereditary algebras*, Illinois J. Math. 33 (1989), Theorem 2. The choice of
a heredity ideal preserving the bound on global dimension is a separate step.
-/

public section

open TauCeti

namespace TwoSidedIdeal

variable {A : Type*} [Ring A] [IsSemilocalRing A]

local notation "B" => (A ⧸ Ring.jacobson A)

/-- The number of heredity layers is at most the number of simple classes.
Neither endpoint needs to be prescribed. -/
theorem HereditySeries.length_le_card_simpleSubmoduleClasses (s : HereditySeries A) :
    s.length ≤ Nat.card (SimpleSubmoduleClasses B B) :=
  s.length_le_card_simpleSubmoduleClasses_of_map_quotientMk_jacobson_lt fun i ↦
    IsHeredityStep.map_quotientMk_jacobson_lt (s.step i)

/-- Construct a full chain by choosing a heredity step preserving an invariant of
the current ideal. Only ideals satisfying the invariant need a successor. -/
theorem _root_.TauCeti.hasHeredityChain_of_step {P : TwoSidedIdeal A → Prop} (h₀ : P ⊥)
    (step : ∀ I, P I → I ≠ ⊤ → ∃ J, IsHeredityStep I J ∧ P J) : HasHeredityChain A := by
  suffices ∀ n : ℕ, ∀ p : HereditySeries A, p.length = n → p.head = ⊥ → P p.last →
      HasHeredityChain A by
    exact this _ (RelSeries.singleton _ ⊥) rfl (RelSeries.head_singleton _)
      (by rwa [RelSeries.last_singleton])
  intro n
  induction n using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨Nat.card (SimpleSubmoduleClasses B B), ?_⟩
    rintro _ h p rfl
    exact (h.not_ge (HereditySeries.length_le_card_simpleSubmoduleClasses p)).elim
  | step n ih =>
    rintro p rfl h₁ hp
    by_cases ht : p.last = ⊤
    · exact hasHeredityChain_iff.mpr ⟨p, h₁, ht⟩
    obtain ⟨J, h, hj⟩ := step p.last hp ht
    refine ih (p.length + 1) (Nat.lt_succ_self _) (p.snoc J h) (p.snoc_length J h)
      ((p.head_snoc J h).trans h₁) ?_
    simpa only [RelSeries.last_snoc] using hj

/-- A semilocal ring has a full heredity chain if its quotient by every proper idempotent
two-sided ideal has a nonzero left heredity ideal. This includes the zero ring. -/
theorem _root_.TauCeti.hasHeredityChain_of_forall_quotient
    (step : ∀ I : TwoSidedIdeal A, I.asIdeal * I.asIdeal = I.asIdeal → I ≠ ⊤ →
      ∃ U : TwoSidedIdeal (A ⧸ I), U ≠ ⊥ ∧ U.IsLeftHeredity) :
    HasHeredityChain A := by
  apply hasHeredityChain_of_step (P := fun I ↦ I.asIdeal * I.asIdeal = I.asIdeal)
    isLeftHeredity_bot.idempotent
  intro I hi ht
  obtain ⟨U, hu, hh⟩ := step I hi ht
  have h := isHeredityStep_comap_mk hu hh
  exact ⟨_, h, asIdeal_mul_self_of_map_mk h.lt.le hi h.isLeftHeredity_map_mk.idempotent⟩

end TwoSidedIdeal
