/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade
public import TauCeti.RingTheory.Jacobson.LeftPerfect
public import TauCeti.RingTheory.TwoSidedIdeal.Idempotent
public import TauCeti.RingTheory.TwoSidedIdeal.RadicalQuotient
import TauCeti.RingTheory.Ideal.Idempotent.Reduction

/-!
# Idempotent ideals of left perfect rings

The idempotent two-sided ideals of a left perfect ring correspond, in order, to
sets of isotypic components of the regular module of its radical quotient. These
components index the simple classes via `TauCeti.simpleSubmoduleClassesEquiv`.
The support realization for semiperfect rings gives surjectivity. Left
T-nilpotence of the radical makes the support reflect inclusion.

A cover among idempotent ideals adds one simple class. Thus every strict chain
extends to a saturated chain from zero to the whole ring attaining the simple-class
bound. This describes the chains to test for the refinement property in V. Dlab and
C. M. Ringel, *Quasi-hereditary algebras*, Illinois J. Math. 33 (1989), Theorem 1.
-/

public section

open TauCeti

namespace TwoSidedIdeal

variable {A : Type*} [Ring A]

local notation "B" => (A ⧸ Ring.jacobson A)

variable (A) [IsLeftPerfectRing A]

/-- Over a left perfect ring, reduction modulo the radical identifies the poset
of idempotent two-sided ideals with all sets of isotypic components. -/
noncomputable def radicalQuotientSupportOrderIso :
    Idempotents A ≃o Set (isotypicComponents B B) := by
  refine OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun I : Idempotents A ↦ I.val.radicalQuotientSupport) ?_) ?_
  · intro I J
    rw [radicalQuotientSupport_le_iff,
      IsLeftPerfectRing.isLeftTNilpotent.map_quotientMk_le_map_quotientMk_iff_of_mul_self_eq
        I.property, asIdeal_le_asIdeal]
    exact Subtype.coe_le_coe
  · intro s
    obtain ⟨e, he, hs⟩ := exists_isIdempotentElem_radicalQuotientSupport_span_eq s
    exact ⟨⟨span {e}, he.asIdeal_span_mul_self⟩, hs⟩

variable {A}

@[simp] theorem radicalQuotientSupportOrderIso_apply (I : Idempotents A) :
    radicalQuotientSupportOrderIso A I = I.val.radicalQuotientSupport := (rfl)

@[simp] theorem radicalQuotientSupport_radicalQuotientSupportOrderIso_symm
    (s : Set (isotypicComponents B B)) :
    ((radicalQuotientSupportOrderIso A).symm s).val.radicalQuotientSupport = s := by
  rw [← radicalQuotientSupportOrderIso_apply, OrderIso.apply_symm_apply]

instance : Finite (Idempotents A) :=
  Finite.of_injective _ (radicalQuotientSupportOrderIso A).injective

/-- A cover in the poset of idempotent ideals adds exactly one isotypic component. -/
theorem Idempotents.covBy_iff_exists_insert {I J : Idempotents A} :
    I ⋖ J ↔ ∃ c ∉ I.val.radicalQuotientSupport,
      insert c I.val.radicalQuotientSupport = J.val.radicalQuotientSupport := by
  rw [← apply_covBy_apply_iff (radicalQuotientSupportOrderIso A),
    radicalQuotientSupportOrderIso_apply, radicalQuotientSupportOrderIso_apply,
    Set.covBy_iff_exists_insert]

/-- The grade of an idempotent ideal counts the simple classes in its support. -/
noncomputable instance : GradeMinOrder ℕ (Idempotents A) :=
  GradeMinOrder.ofCovBy (fun I ↦ I.val.radicalQuotientSupport.ncard)
    (fun I h ↦ by simp [isMin_iff_eq_bot.mp h]) fun _ _ h ↦ by
      obtain ⟨c, hc, he⟩ := Idempotents.covBy_iff_exists_insert.mp h
      rw [← he, Set.ncard_insert_of_notMem hc]

theorem Idempotents.grade_eq (I : Idempotents A) :
    grade ℕ I = I.val.radicalQuotientSupport.ncard := by simp

/-- Every strict chain of idempotent ideals embeds in a saturated chain from zero
to the whole ring with one step for each simple class. -/
theorem _root_.LTSeries.exists_relSeries_covBy_length_eq_card_simpleSubmoduleClasses
    (s : LTSeries (Idempotents A)) :
    ∃ (t : RelSeries {(I, J) : Idempotents A × Idempotents A | I ⋖ J})
      (i : Fin (s.length + 1) ↪ Fin (t.length + 1)),
      t ∘ i = s ∧ t.head = ⊥ ∧ t.last = ⊤ ∧
        t.length = Nat.card (SimpleSubmoduleClasses B B) := by
  obtain ⟨t, i, hi, h₀, h₁⟩ := s.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot
  refine ⟨t, i, hi, h₀, h₁, ?_⟩
  rw [t.length_eq_grade_last_sub_grade_head, h₀, h₁,
    Nat.card_congr (simpleSubmoduleClassesEquiv B B)]
  simp

end TwoSidedIdeal
