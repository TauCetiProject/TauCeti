/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Topology.Order.OrderClosed

/-!
# Counting disjoint closed intervals

In a separable densely ordered space, a family of disjoint closed intervals of positive
length can be indexed only by a countable type. Requiring positive length rules out, for
instance, the family of all singleton intervals in the real line.
-/

public section

open Set Function TopologicalSpace

/-- Pairwise disjoint nondegenerate closed intervals in a separable densely ordered space
form a countable family. -/
theorem Pairwise.countable_of_disjoint_Icc {α ι : Type*} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [ClosedIicTopology α] [ClosedIciTopology α] [SeparableSpace α]
    {a b : ι → α}
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) (hab : ∀ i, a i < b i) :
    Countable ι := by
  have ho : Pairwise (Disjoint on fun i ↦ Ioo (a i) (b i)) :=
    pairwise_disjoint_mono hd fun _ ↦ Ioo_subset_Icc_self
  exact ho.countable_of_isOpen_disjoint (fun _ ↦ isOpen_Ioi.inter isOpen_Iio)
    fun i ↦ nonempty_Ioo.mpr (hab i)
