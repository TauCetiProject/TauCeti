/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.IsobaricTwists
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The parity condition for formal Arthur parameters

For a self-dual cuspidal label of sign ε, the block of dimension n + 1 has sign
ε times (-1)^n. Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, §2.4, requires even multiplicity for blocks of the opposite sign
to the target. This condition can be checked on the isobaric twists alone.
Every string stays in one parity class, and taking adjacent differences within
that class recovers the block counts. The determinant condition is separate.
-/

public section

namespace TauCeti.Langlands

open Multiset

/-- For one label, even multiplicity on the wrong sign is equivalent to even
multiplicity at every nonnegative doubled exponent of that sign. -/
theorem even_count_bind_twistString_iff (s : Multiset ℕ) (ε δ : ℤˣ) :
    (∀ k : ℕ, ε * (-1) ^ k ≠ δ → Even ((s.bind twistString).count (k : ℤ))) ↔
      ∀ n : ℕ, ε * (-1) ^ n ≠ δ → Even (s.count n) := by
  have step (k : ℕ) : ε * (-1) ^ (k + 2) = ε * (-1) ^ k := by
    simp [pow_add]
  have recCount (k : ℕ) := count_bind_twistString s k
  simp only [even_iff_two_dvd]
  constructor
  · intro h k hk
    have h₀ := h k hk
    have h₂ := h (k + 2) (by rwa [step])
    rw [recCount] at h₀
    push_cast at h₂
    omega
  · intro h k hk
    induction d : s.sum - k using Nat.strong_induction_on generalizing k with
    | ind d ih =>
      by_cases htop : k ≥ s.sum
      · have hz : (k : ℤ) + 2 ∉ s.bind twistString := by
          simp only [mem_bind, mem_twistString]
          rintro ⟨n, hn, _, hkn, _⟩
          have := Multiset.le_sum_of_mem hn
          omega
        rw [recCount, count_eq_zero_of_notMem hz, add_zero]
        exact h k hk
      · have h₂ := ih (s.sum - (k + 2)) (by omega) (k + 2) (by rwa [step]) rfl
        push_cast at h₂
        rw [recCount]
        exact Nat.dvd_add (h k hk) h₂

/-- Test the classical parity condition directly on labelled twists. Here d is
duality (conjugate duality for unitary groups), ε gives the cuspidal signs at
fixed labels, and δ is the required sign of the dual group. -/
theorem even_count_isobaricTwists_iff {α : Type*} [DecidableEq α]
    (s : Multiset (α × ℕ)) (d : α → α) (ε : α → ℤˣ) (δ : ℤˣ) :
    (∀ a, d a = a → ∀ k : ℕ, ε a * (-1) ^ k ≠ δ →
      Even ((isobaricTwists s).count (a, (k : ℤ)))) ↔
    ∀ a, d a = a → ∀ n : ℕ, ε a * (-1) ^ n ≠ δ → Even (s.count (a, n)) := by
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  simp only [← count_filterMap_fst_eq_some_snd, filterMap_isobaricTwists]
  exact even_count_bind_twistString_iff _ _ _

end TauCeti.Langlands
