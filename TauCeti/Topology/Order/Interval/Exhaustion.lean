/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic

/-!
# Exhaustion of order-connected sets by closed intervals

In a second countable linear order with the order topology, every nonempty order-connected set is
the union of an increasing sequence of closed intervals `Icc (a n) (b n)`, with `a` antitone and `b`
monotone. This covers all the intervals `Iic a`, `Iio a`, `Ici a`, `Ioi a`, `Ioo a b`, `Ioc a b`,
`Ico a b` and `univ` at once. If the order has at least two points, some `Icc a b` is empty, and the
empty set is such a union too.
-/

public section

open Filter Set

/-- In a linear order which is second countable for the order topology, a nonempty order-connected
set is the union of an increasing sequence of closed intervals. -/
theorem Set.OrdConnected.exists_iUnion_Icc_eq {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [SecondCountableTopology α] {s : Set α} (hs : s.OrdConnected)
    (hs_nonempty : s.Nonempty) :
    ∃ a b : ℕ → α, Antitone a ∧ Monotone b ∧ ⋃ n, Icc (a n) (b n) = s := by
  -- the instance `orderTopology_of_ordConnected` then gives `OrderTopology s`
  have : s.OrdConnected := hs
  have := hs_nonempty.to_subtype
  obtain ⟨a, ha, ha_tendsto⟩ := exists_seq_antitone_tendsto_atTop_atBot s
  obtain ⟨b, hb, hb_tendsto⟩ := exists_seq_monotone_tendsto_atTop_atTop s
  refine ⟨fun n ↦ a n, fun n ↦ b n, fun _ _ h ↦ ha h, fun _ _ h ↦ hb h, ?_⟩
  refine subset_antisymm (iUnion_subset fun n ↦ hs.out (a n).property (b n).property) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := ((ha_tendsto.eventually_le_atBot ⟨x, hx⟩).and
    (hb_tendsto.eventually_ge_atTop ⟨x, hx⟩)).exists
  exact mem_iUnion.mpr ⟨n, hn⟩

/-- In a linear order with at least two points which is second countable for the order topology,
every order-connected set, possibly empty, is the union of an increasing sequence of closed
intervals. -/
theorem Set.OrdConnected.exists_monotone_iUnion_Icc_eq {α : Type*} [LinearOrder α] [Nontrivial α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α] {s : Set α}
    (hs : s.OrdConnected) :
    ∃ a b : ℕ → α, Monotone (fun n ↦ Icc (a n) (b n)) ∧ ⋃ n, Icc (a n) (b n) = s := by
  rcases s.eq_empty_or_nonempty with rfl | hs_nonempty
  · obtain ⟨x, y, hxy⟩ := exists_pair_lt α
    exact ⟨fun _ ↦ y, fun _ ↦ x, monotone_const, by simp [hxy]⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := hs.exists_iUnion_Icc_eq hs_nonempty
    exact ⟨a, b, fun _ _ h ↦ Icc_subset_Icc (ha h) (hb h), hab⟩
