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
when the ring has no chain condition on ideals. It shows that a ring with a full
heredity chain has nilpotent Jacobson radical.

## References

* V. Dlab and C. M. Ringel, *A construction for quasi-hereditary algebras*,
  Compositio Math. 70 (1989), §4.
-/

public section

namespace TwoSidedIdeal

open TauCeti

universe u

variable {A : Type u} [Ring A]

/-- A chain from `J` to the whole ring through `I` amounts to a chain from
`J` to `I` and a full chain in the quotient by `I`. -/
theorem exists_hereditySeries_through_iff (J I : TwoSidedIdeal A) :
    (∃ s : HereditySeries A, s.head = J ∧ s.last = ⊤ ∧ I ∈ s) ↔
      (∃ t : HereditySeries A, t.head = J ∧ t.last = I) ∧ HasHeredityChain (A ⧸ I) := by
  rw [hasHeredityChain_quotient_iff]
  constructor
  · rintro ⟨s, hs, ht, i, rfl⟩
    exact ⟨⟨s.take i, (s.head_take i).trans hs, s.last_take i⟩,
      s.drop i, s.head_drop i, (s.last_drop i).trans ht⟩
  · rintro ⟨⟨s, hs, hi⟩, t, hi', ht⟩
    have h := hi.trans hi'.symm
    refine ⟨s.smash t h, (RelSeries.head_smash h).trans hs,
      (RelSeries.last_smash h).trans ht, ?_⟩
    obtain ⟨i, he⟩ := s.last_mem
    exact ⟨_, (RelSeries.smash_castLE h i).trans (he.trans hi)⟩

/-- Chain recursion with the number of strict layers specified. The chosen
ideal may be the whole ring, in which case the quotient series has length zero. -/
theorem exists_hereditySeries_length_succ_iff (A : Type u) [Ring A] (n : ℕ) :
    (∃ s : HereditySeries A, s.head = ⊥ ∧ s.last = ⊤ ∧ s.length = n + 1) ↔
      ∃ I : TwoSidedIdeal A, I ≠ ⊥ ∧ I.IsLeftHeredity ∧
        ∃ t : HereditySeries (A ⧸ I), t.head = ⊥ ∧ t.last = ⊤ ∧ t.length = n := by
  constructor
  · rintro ⟨s, hs, ht, hn⟩
    have hp : s.length ≠ 0 := hn.symm ▸ Nat.succ_ne_zero n
    let t := s.tail hp
    -- The first step joins the head to the head of the tail, as in cons_self_tail.
    have e : IsHeredityStep s.head t.head := s.step ⟨0, Nat.pos_of_ne_zero hp⟩
    rw [hs, isHeredityStep_bot_iff] at e
    refine ⟨t.head, e.1, e.2, (exists_hereditySeries_quotient_iff t.head n).mpr
      ⟨t, rfl, (s.last_tail hp).trans ht, ?_⟩⟩
    simp [t, hn]
  · rintro ⟨I, hi, hh, h⟩
    obtain ⟨t, ht, ht', hn⟩ := (exists_hereditySeries_quotient_iff I n).mp h
    have e : IsHeredityStep ⊥ t.head := by
      rw [ht, isHeredityStep_bot_iff]
      exact ⟨hi, hh⟩
    exact ⟨t.cons ⊥ e, t.head_cons .., (t.last_cons ..).trans ht', by simp [hn]⟩

/-- A zero-length full chain forces both endpoints to coincide. -/
private theorem bot_eq_top_of_length_eq_zero (s : HereditySeries A)
    (hs : s.head = ⊥) (ht : s.last = ⊤) (hn : s.length = 0) : (⊥ : TwoSidedIdeal A) = ⊤ :=
  hs.symm.trans ((s.subsingleton_of_length_eq_zero hn s.head_mem s.last_mem).trans ht)

/-- The singleton series at zero is a full heredity chain in the zero ring. -/
theorem _root_.TauCeti.HasHeredityChain.of_subsingleton [Subsingleton A] :
    HasHeredityChain A :=
  hasHeredityChain_iff.mpr
    ⟨RelSeries.singleton _ ⊥, RelSeries.head_singleton _, Subsingleton.elim _ _⟩

/-- A nonzero ring admits a full chain if and only if a nonzero left heredity
ideal can be removed leaving a quotient with a full chain. -/
theorem _root_.TauCeti.hasHeredityChain_iff_exists_isLeftHeredity [Nontrivial A] :
    HasHeredityChain A ↔
      ∃ I : TwoSidedIdeal A, I ≠ ⊥ ∧ I.IsLeftHeredity ∧ HasHeredityChain (A ⧸ I) := by
  rw [hasHeredityChain_iff]
  constructor
  · rintro ⟨s, hs, ht⟩
    cases hn : s.length with
    | zero => exact (bot_ne_top (bot_eq_top_of_length_eq_zero s hs ht hn)).elim
    | succ n =>
      obtain ⟨I, hi, hh, t, ht, ht', _⟩ :=
        (exists_hereditySeries_length_succ_iff A n).mp ⟨s, hs, ht, hn⟩
      exact ⟨I, hi, hh, hasHeredityChain_iff.mpr ⟨t, ht, ht'⟩⟩
  · rintro ⟨I, hi, hh, h⟩
    obtain ⟨t, ht, ht'⟩ := hasHeredityChain_iff.mp h
    obtain ⟨s, hs, hs', _⟩ := (exists_hereditySeries_length_succ_iff A t.length).mpr
      ⟨I, hi, hh, t, ht, ht', rfl⟩
    exact ⟨s, hs, hs'⟩

/-- To prove a property for rings with a full heredity chain, start with
the zero ring and lift the property across one heredity layer at a time. -/
@[elab_as_elim]
theorem _root_.TauCeti.HasHeredityChain.induction_on (h : HasHeredityChain A)
    {motive : ∀ (B : Type u), [Ring B] → Prop}
    (zero : ∀ (B : Type u) [Ring B] [Subsingleton B], motive B)
    (step : ∀ (B : Type u) [Ring B] (K : TwoSidedIdeal B), K ≠ ⊥ → K.IsLeftHeredity →
      HasHeredityChain (B ⧸ K) → motive (B ⧸ K) → motive B) : motive A := by
  obtain ⟨s, hs, ht⟩ := hasHeredityChain_iff.mp h
  suffices ∀ n : ℕ, ∀ (B : Type u) [Ring B], (∃ t : HereditySeries B,
      t.head = ⊥ ∧ t.last = ⊤ ∧ t.length = n) → motive B from
    this s.length A ⟨s, hs, ht, rfl⟩
  intro n
  induction n with
  | zero =>
    rintro B _ ⟨t, h₁, h₂, hn⟩
    have := TwoSidedIdeal.subsingleton_iff.mp
      (subsingleton_of_bot_eq_top (bot_eq_top_of_length_eq_zero t h₁ h₂ hn))
    exact zero B
  | succ n ih =>
    intro B _ hex
    obtain ⟨K, hk, hh, t, h₁, h₂, hn⟩ := (exists_hereditySeries_length_succ_iff B n).mp hex
    exact step B K hk hh (hasHeredityChain_iff.mpr ⟨t, h₁, h₂⟩)
      (ih _ ⟨t, h₁, h₂, hn⟩)

/-- The Jacobson radical of a ring with a full heredity chain is nilpotent. In particular a
semilocal ring with a full heredity chain is semiprimary. -/
theorem _root_.TauCeti.HasHeredityChain.isNilpotent_jacobson (h : HasHeredityChain A) :
    IsNilpotent (Ring.jacobson A) := by
  refine h.induction_on (motive := fun B _ ↦ IsNilpotent (Ring.jacobson B)) ?_ ?_
  · intro B _ _
    exact ⟨1, Subsingleton.elim _ _⟩
  · rintro B _ K - hK - ⟨n, hn⟩
    let f := Quotient.mkRingHom K
    have : RingHomSurjective f := ⟨Quotient.mkRingHom_surjective K⟩
    have hpow (k : ℕ) : Ring.jacobson B ^ k ≤ (Ring.jacobson (B ⧸ K) ^ k).comap f := by
      induction k with
      | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
      | succ k ih =>
        rw [Submodule.pow_succ, Submodule.pow_succ, Ideal.mul_le]
        intro a ha b hb
        rw [Ideal.mem_comap, map_mul]
        exact Ideal.mul_mem_mul (ih ha) (Ring.le_comap_jacobson f hb)
    have hle : Ring.jacobson B ^ (n + 1) ≤ K.asIdeal := fun a ha ↦ by
      have h₀ : f a ∈ Ring.jacobson (B ⧸ K) ^ (n + 1) := hpow (n + 1) ha
      rw [Submodule.pow_succ, hn, Submodule.zero_eq_bot, Submodule.bot_mul, Submodule.mem_bot,
        Quotient.coe_mkRingHom, Quotient.eq_zero_iff_mem] at h₀
      exact mem_asIdeal.mpr h₀
    -- The radical is nilpotent modulo `K`, and `K` squeezes one further factor to zero.
    refine ⟨n + 1 + 1 + (n + 1), bot_unique ?_⟩
    rw [Submodule.pow_add _ n.succ_ne_zero, Submodule.pow_succ]
    exact (Ideal.mul_mono (Ideal.mul_mono_left hle) hle).trans_eq hK.radical

end TwoSidedIdeal
