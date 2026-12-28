/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.TwistString.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Lattice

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
  · intro h k
    induction k using Nat.strong_decreasing_induction with
    | base =>
      obtain ⟨b, hb⟩ := (s.bind twistString).toFinset.bddAbove
      refine ⟨b.toNat, fun m hm _ => ?_⟩
      have hz : (m : ℤ) ∉ s.bind twistString := by
        intro hmem
        have := hb (Multiset.mem_toFinset.mpr hmem)
        omega
      rw [count_eq_zero_of_notMem hz]
      exact dvd_zero _
    | step k ih =>
      intro hk
      have h₂ := ih (k + 2) (by omega) (by rwa [step])
      push_cast at h₂
      rw [recCount]
      exact Nat.dvd_add (h k hk) h₂

end TauCeti.Langlands
