/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.IntermediateValue

/-!
# The image of an interval under a unimodal function

A continuous function on `[a, b]` that is monotone on `[a, m]` and antitone on `[m, b]` takes
exactly the values between the smaller of its two end values and its value at `m`. This extends
`ContinuousOn.image_Icc_of_monotoneOn` and `ContinuousOn.image_Icc_of_antitoneOn`, the cases
`m = b` and `m = a`.
-/

public section

open Set

variable {α β : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]

/-- The image of `[a, b]` under a continuous function that is monotone on `[a, m]` and antitone on
`[m, b]` is the interval from the smaller of the two end values to the value at `m`. -/
theorem ContinuousOn.image_Icc_of_monotoneOn_of_antitoneOn {f : α → β} {a m b : α} (ham : a ≤ m)
    (hmb : m ≤ b) (hf : ContinuousOn f (Icc a b)) (hmono : MonotoneOn f (Icc a m))
    (hanti : AntitoneOn f (Icc m b)) : f '' Icc a b = Icc (min (f a) (f b)) (f m) := by
  have hup : f '' Icc a m = Icc (f a) (f m) :=
    (hf.mono (Icc_subset_Icc_right hmb)).image_Icc_of_monotoneOn ham hmono
  have hdown : f '' Icc m b = Icc (f b) (f m) :=
    (hf.mono (Icc_subset_Icc_left ham)).image_Icc_of_antitoneOn hmb hanti
  rw [← Icc_union_Icc_eq_Icc ham hmb, image_union, hup, hdown,
    Icc_union_Icc' (hanti ⟨le_rfl, hmb⟩ ⟨hmb, le_rfl⟩ hmb) (hmono ⟨le_rfl, ham⟩ ⟨ham, le_rfl⟩ ham),
    max_self]
