/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Algebra.Order.Group.CompleteLattice
import TauCeti.Topology.Order.Interval.Compact
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Record points in a window

A record point of a function `f` on a linear order is a point `t` with `f s ≤ f t` for every
`s ≤ t`. This file characterizes the windows `[a, b]` that contain a record point of an upper
semicontinuous function, on an order with a least element and compact closed intervals such as
`[0, ∞)`: they are those over which the supremum of `f` is at least its supremum up to `a`. Indeed
a point at which `f` is maximal over such a window is a record point.

For a function with values in an ordered group, the criterion for the window `[a, a + ε]` compares
the drawdown `sup_{s ≤ a} f s - f a` with the maximal increase `sup_{u ≤ ε} (f (a + u) - f a)`.

## Main results

* `UpperSemicontinuousOn.exists_mem_Icc_forall_le_iff`: the criterion for a window `[a, b]`.
* `UpperSemicontinuousOn.exists_mem_Icc_add_forall_le_iff`: the criterion for a window `[a, a + ε]`,
  in terms of the drawdown at `a` and the maximal increase over the window.
-/

public section

open Set

namespace UpperSemicontinuousOn

variable {α β : Type*} [LinearOrder α] [OrderBot α] [TopologicalSpace α] [CompactIccSpace α]
  [ConditionallyCompleteLinearOrder β] {f : α → β}

/-- An upper semicontinuous function `f` has a record point in the window `[a, b]`, that is, a point
`t` with `f s ≤ f t` for every `s ≤ t`, if and only if its supremum up to `a` is at most its
supremum over the window. -/
theorem exists_mem_Icc_forall_le_iff {a b : α} (hf : UpperSemicontinuousOn f (Iic b))
    (hab : a ≤ b) :
    (∃ t ∈ Icc a b, ∀ s ≤ t, f s ≤ f t) ↔ ⨆ s : Iic a, f s ≤ ⨆ t : Icc a b, f t := by
  have hwin : UpperSemicontinuousOn f (Icc a b) := hf.mono Icc_subset_Iic_self
  constructor
  · rintro ⟨t, ht, hrec⟩
    have : Nonempty (Iic a) := ⟨⟨a, le_rfl⟩⟩
    have hle : ⨆ s : Iic a, f s ≤ f t :=
      ciSup_le fun s ↦ hrec s ((mem_Iic.1 s.property).trans ht.1)
    exact hle.trans (hwin.le_iSup_of_mem isCompact_Icc ht)
  · intro h
    -- A point at which `f` is maximal over the window is a record point.
    obtain ⟨t, ht, hmax⟩ := hwin.exists_mem_eq_iSup isCompact_Icc (nonempty_Icc.2 hab)
    refine ⟨t, ht, fun s hs ↦ hmax ▸ ?_⟩
    rcases le_total s a with hsa | has
    · exact ((hf.mono (Iic_subset_Iic.2 hab)).le_iSup_of_mem TauCeti.isCompact_Iic hsa).trans h
    · exact hwin.le_iSup_of_mem isCompact_Icc ⟨has, hs.trans ht.2⟩

/-- An upper semicontinuous function `f` with values in an ordered group has a record point in the
window `[a, a + ε]` if and only if its drawdown `(⨆ s : Set.Iic a, f s) - f a` at `a` is at most
its maximal increase `⨆ u : Set.Iic ε, (f (a + u) - f a)` over that window. -/
theorem exists_mem_Icc_add_forall_le_iff [AddCommMonoid α] [CanonicallyOrderedAdd α]
    [AddLeftReflectLE α] [AddCommGroup β] [IsOrderedAddMonoid β] {a ε : α}
    (hf : UpperSemicontinuousOn f (Iic (a + ε))) :
    (∃ t ∈ Icc a (a + ε), ∀ s ≤ t, f s ≤ f t) ↔
      (⨆ s : Iic a, f s) - f a ≤ ⨆ u : Iic ε, (f (a + u) - f a) := by
  have : Nonempty (Iic ε) := ⟨⟨ε, le_rfl⟩⟩
  have hadd (u : Iic ε) : a + u ∈ Icc a (a + ε) := ⟨le_self_add, by gcongr; exact u.property⟩
  -- Translation by `a` maps `[0, ε]` onto the window.
  have hsurj : Function.Surjective fun u : Iic ε ↦ (⟨a + u, hadd u⟩ : Icc a (a + ε)) := by
    rintro ⟨t, hat, ht⟩
    obtain ⟨u, rfl⟩ := exists_add_of_le hat
    exact ⟨⟨u, le_of_add_le_add_left ht⟩, rfl⟩
  have hbdd : BddAbove (range fun u : Iic ε ↦ f (a + u)) :=
    ((hf.mono Icc_subset_Iic_self).bddAbove_of_isCompact isCompact_Icc).mono <|
      range_subset_iff.2 fun u ↦ mem_image_of_mem f (hadd u)
  rw [hf.exists_mem_Icc_forall_le_iff le_self_add, ← ciSup_sub hbdd, sub_le_sub_iff_right,
    ← hsurj.iSup_comp]

end UpperSemicontinuousOn
