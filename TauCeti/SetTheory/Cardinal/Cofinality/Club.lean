/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-!
# Stationary sets and closed unbounded sets

In a well-order whose cofinality is not `ℵ₀`, a stationary set stays stationary after
intersection with a closed unbounded set.
-/

public section

open Cardinal Set

/-- In a well-order whose cofinality is not `ℵ₀`, the intersection of a stationary set and a closed
unbounded set is stationary. -/
theorem IsStationary.inter_isClub {α : Type*} [LinearOrder α] [WellFoundedLT α] {s t : Set α}
    (hα : Order.cof α ≠ ℵ₀) (hs : IsStationary s) (ht : IsClub t) : IsStationary (s ∩ t) := by
  intro u hu
  simpa only [inter_assoc] using hs (ht.inter hα hu)
