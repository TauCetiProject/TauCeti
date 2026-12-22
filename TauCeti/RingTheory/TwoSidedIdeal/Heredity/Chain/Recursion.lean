/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Quotient
import TauCeti.RingTheory.TwoSidedIdeal.Basic

/-!
# Cutting and building full heredity chains

A full chain through a prescribed ideal consists of a lower chain ending
there and a full chain in its quotient. In particular a nonempty full chain
can be built by choosing a nonzero heredity ideal and continuing in the
quotient. The length formula gives induction on the number of layers even
when the ring has no chain condition on ideals.

## References

* V. Dlab and C. M. Ringel, *A construction for quasi-hereditary algebras*,
  Compositio Math. 70 (1989), §4.
-/

public section

namespace TwoSidedIdeal

open TauCeti

universe u

variable {A : Type u} [Ring A] {I J : TwoSidedIdeal A}
  {l : List (TwoSidedIdeal A)}

/-- A full chain containing a prescribed ideal amounts to a chain below it
and a full chain in the quotient. Both extreme choices of ideal are allowed. -/
theorem exists_isHeredityChain_through_iff (I : TwoSidedIdeal A) :
    (∃ l, IsHeredityChain ⊥ ⊤ l ∧ I ∈ (⊥ :: l)) ↔
      (∃ a, IsHeredityChain ⊥ I a) ∧ HasHeredityChain (A ⧸ I) := by
  rw [hasHeredityChain_quotient_iff]
  constructor
  · rintro ⟨l, h, hi⟩
    obtain ⟨a, b, _, ha, hb⟩ := h.split_of_mem hi
    exact ⟨⟨a, ha⟩, b, hb⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    refine ⟨a ++ b, ha.append hb, ?_⟩
    rw [← List.cons_append]
    exact List.mem_append_left _ ha.end_mem

/-- Concatenate a lower chain and the lift of a quotient chain, with the
quotient's initial zero ideal represented just once at the cut. -/
theorem IsHeredityChain.append_quotient (h : IsHeredityChain J I l)
    {r : List (TwoSidedIdeal (A ⧸ I))} (hr : IsHeredityChain ⊥ ⊤ r) :
    IsHeredityChain J ⊤ (l ++ r.map (comap (Quotient.mk I))) :=
  h.append (isHeredityChain_comap_mk_bot_top_iff.mpr hr)

/-- The first ideal and upper chain of a nonempty full chain. -/
theorem isHeredityChain_bot_top_cons_iff :
    IsHeredityChain ⊥ ⊤ (I :: l) ↔ I ≠ ⊥ ∧ I.IsLeftHeredity ∧ IsHeredityChain I ⊤ l := by
  rw [isHeredityChain_cons_iff, isHeredityStep_bot_iff, and_assoc]

/-- Chain recursion with the number of strict layers specified. The chosen
ideal may be the whole ring, in which case the quotient chain is empty. -/
theorem exists_isHeredityChain_length_succ_iff (A : Type u) [Ring A] (n : ℕ) :
    (∃ l : List (TwoSidedIdeal A), IsHeredityChain ⊥ ⊤ l ∧ l.length = n + 1) ↔
      ∃ I : TwoSidedIdeal A, I ≠ ⊥ ∧ I.IsLeftHeredity ∧
        ∃ r : List (TwoSidedIdeal (A ⧸ I)), IsHeredityChain ⊥ ⊤ r ∧ r.length = n := by
  constructor
  · rintro ⟨_ | ⟨I, l⟩, h, hl⟩
    · simp at hl
    obtain ⟨hi, hh, ht⟩ := isHeredityChain_bot_top_cons_iff.mp h
    exact ⟨I, hi, hh, _, ht.quotient, by simpa using hl⟩
  · rintro ⟨I, hi, hh, r, hr, rfl⟩
    exact ⟨_, isHeredityChain_bot_top_cons_iff.mpr
      ⟨hi, hh, isHeredityChain_comap_mk_bot_top_iff.mpr hr⟩, by simp⟩

/-- A nonzero ring admits a full chain if and only if a nonzero left heredity
ideal can be removed leaving a quotient with a full chain. -/
theorem _root_.TauCeti.hasHeredityChain_iff_exists_isLeftHeredity [Nontrivial A] :
    HasHeredityChain A ↔
      ∃ I : TwoSidedIdeal A, I ≠ ⊥ ∧ I.IsLeftHeredity ∧ HasHeredityChain (A ⧸ I) := by
  rw [hasHeredityChain_iff]
  constructor
  · rintro ⟨_ | ⟨I, l⟩, h⟩
    · exact (bot_ne_top (isHeredityChain_nil_iff.mp h)).elim
    obtain ⟨hi, hh, ht⟩ := isHeredityChain_bot_top_cons_iff.mp h
    exact ⟨I, hi, hh, hasHeredityChain_quotient_iff.mpr ⟨_, ht⟩⟩
  · rintro ⟨I, hi, hh, hr⟩
    obtain ⟨l, hl⟩ := hasHeredityChain_quotient_iff.mp hr
    exact ⟨_, isHeredityChain_bot_top_cons_iff.mpr ⟨hi, hh, hl⟩⟩

/-- To prove a property for rings with a full heredity chain, start with
the zero ring and lift the property across one heredity layer at a time. -/
@[elab_as_elim]
theorem _root_.TauCeti.HasHeredityChain.induction_on (h : HasHeredityChain A)
    {motive : ∀ (B : Type u), [Ring B] → Prop}
    (zero : ∀ (B : Type u) [Ring B] [Subsingleton B], motive B)
    (step : ∀ (B : Type u) [Ring B] (K : TwoSidedIdeal B), K ≠ ⊥ → K.IsLeftHeredity →
      HasHeredityChain (B ⧸ K) → motive (B ⧸ K) → motive B) : motive A := by
  obtain ⟨l, hl⟩ := hasHeredityChain_iff.mp h
  suffices ∀ n : ℕ, ∀ (B : Type u) [Ring B], (∃ r : List (TwoSidedIdeal B),
      IsHeredityChain ⊥ ⊤ r ∧ r.length = n) → motive B from this l.length A ⟨l, hl, rfl⟩
  intro n
  induction n with
  | zero =>
    rintro B _ ⟨r, hr, hn⟩
    rw [List.length_eq_zero_iff.mp hn, isHeredityChain_nil_iff] at hr
    have := TwoSidedIdeal.subsingleton_iff.mp (subsingleton_of_bot_eq_top hr)
    exact zero B
  | succ n ih =>
    intro B _ hex
    obtain ⟨K, hk, hh, r, hr, hn⟩ := (exists_isHeredityChain_length_succ_iff B n).mp hex
    exact step B K hk hh (hasHeredityChain_iff.mpr ⟨r, hr⟩) (ih _ ⟨r, hr, hn⟩)

end TwoSidedIdeal
