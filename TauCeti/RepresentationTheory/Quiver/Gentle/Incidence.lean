/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Incidences and padding

For a relation between two sets of size at most two, count every element on the right
and every element on the left with no partner. The count is at most two if each row
and column of the complementary relation contains at most one pair. It vanishes
exactly when both sets are empty. This bounds the number of visits to a vertex by
maximal gentle paths. Padding adds the missing positions to a fibre of size at most two.
-/

public section

namespace TauCeti.Incidence

variable {A B X : Type*}

/-- If each side has at most two elements and each row and column of the complement
has at most one entry, the right side together with all unrelated elements on
the left has at most two elements. -/
theorem card_incidence_le_two (R : A → B → Prop) (hA : ENat.card A ≤ 2) (hB : ENat.card B ≤ 2)
    (hrow : ∀ a, Subsingleton {b // ¬ R a b}) (hcol : ∀ b, Subsingleton {a // ¬ R a b}) :
    ENat.card (B ⊕ {a // ∀ b, ¬ R a b}) ≤ 2 := by
  rw [ENat.card_sum]
  rcases isEmpty_or_nonempty B with he | hb₀
  · rw [(ENat.card_eq_zero_iff_empty _).mpr he, zero_add]
    exact (ENat.card_le_card_of_injective Subtype.val_injective).trans hA
  rcases isEmpty_or_nonempty {a // ∀ y, ¬ R a y} with he | ⟨⟨a, ha⟩⟩
  · rw [(ENat.card_eq_zero_iff_empty _).mpr he, add_zero]
    exact hB
  have hb : Subsingleton B :=
    ⟨fun x y => congrArg Subtype.val ((hrow a).elim ⟨x, ha x⟩ ⟨y, ha y⟩)⟩
  have hu : Subsingleton {a // ∀ y, ¬ R a y} := by
    obtain ⟨b⟩ := hb₀
    refine ⟨fun x y => Subtype.ext ?_⟩
    have e := (hcol b).elim ⟨x.val, x.property b⟩ ⟨y.val, y.property b⟩
    exact congrArg (fun z : {a // ¬ R a b} => z.val) e
  exact (add_le_add ENat.card_le_one ENat.card_le_one).trans_eq one_add_one_eq_two

/-- The incidence type is empty exactly when both sides are empty. -/
theorem isEmpty_incidence_iff (R : A → B → Prop) :
    IsEmpty (B ⊕ {a // ∀ b, ¬ R a b}) ↔ IsEmpty A ∧ IsEmpty B := by
  constructor
  · intro h
    have hB : IsEmpty B := ⟨fun b => h.false (.inl b)⟩
    exact ⟨⟨fun a => h.false (.inr ⟨a, fun b => isEmptyElim b⟩)⟩, hB⟩
  · rintro ⟨ha, hb⟩
    infer_instance

/-- Adjoin a distinct formal position for each missing element up to two. -/
abbrev Padded (X : Type*) := X ⊕ Fin (2 - Nat.card X)

/-- Padding any type of size at most two gives exactly two positions. -/
theorem card_padded (h : ENat.card X ≤ 2) : Nat.card (Padded X) = 2 := by
  have : Finite X := ENat.card_lt_top.mp (h.trans_lt (ENat.natCast_lt_top 2))
  rw [Padded, Nat.card_sum, Nat.card_fin, Nat.add_sub_of_le]
  simpa using ENat.toNat_le_toNat h (ENat.natCast_ne_top 2)

end TauCeti.Incidence
