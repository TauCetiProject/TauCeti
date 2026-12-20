/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Open intervals and their endpoints

For an order-connected set that is a neighbourhood of a point approachable from both sides,
`Set.OrdConnected.exists_Ioo_subset_of_isLUB` and `Set.OrdConnected.exists_Ioo_subset_of_isGLB`
give open subintervals around the point reaching a specified endpoint.

In a densely ordered conditionally complete linear order without endpoints, such as `ℝ`, a
preconnected set is an interval with endpoints `sInf s` and `sSup s`
(`IsPreconnected.mem_intervals`). When the set is also open, the endpoints it contains lie in its
interior, so it is an open interval:

* `IsPreconnected.eq_Ioo_csInf_csSup_of_isOpen`: a nonempty bounded one is `(sInf s, sSup s)`;
* `IsPreconnected.eq_Ioi_csInf_of_isOpen`: one bounded below but not above is `(sInf s, ∞)`;
* `IsPreconnected.eq_Iio_csSup_of_isOpen`: one bounded above but not below is `(-∞, sSup s)`.

An unbounded preconnected set is the whole space (`IsPreconnected.eq_univ_of_unbounded`).
-/

public section

open Filter Set Topology

/-- If an order-connected set is a neighbourhood of `x` and points approach `x` from both
sides, it contains an open interval around `x` reaching its least upper bound. -/
theorem Set.OrdConnected.exists_Ioo_subset_of_isLUB {α : Type*} [LinearOrder α]
    [TopologicalSpace α] {s : Set α} (hs : s.OrdConnected) {x b : α}
    [NeBot (𝓝[<] x)] [NeBot (𝓝[>] x)] (hx : s ∈ 𝓝 x) (hb : IsLUB s b) :
    ∃ a < x, x < b ∧ Ioo a b ⊆ s := by
  obtain ⟨a, ha, has⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin (Iio x) hx)
  obtain ⟨c, hc, hcs⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin (Ioi x) hx)
  refine ⟨a, ha, (lt_isLUB_iff hb).2 ⟨c, hcs, hc⟩, fun t ht ↦ ?_⟩
  obtain ⟨d, hd, htd⟩ := (lt_isLUB_iff hb).1 ht.2
  exact hs.out has hd ⟨ht.1.le, htd.le⟩

/-- If an order-connected set is a neighbourhood of `x` and points approach `x` from both
sides, it contains an open interval around `x` reaching its greatest lower bound. -/
theorem Set.OrdConnected.exists_Ioo_subset_of_isGLB {α : Type*} [LinearOrder α]
    [TopologicalSpace α] {s : Set α} (hs : s.OrdConnected) {x a : α}
    [NeBot (𝓝[<] x)] [NeBot (𝓝[>] x)] (hx : s ∈ 𝓝 x) (ha : IsGLB s a) :
    ∃ b > x, a < x ∧ Ioo a b ⊆ s := by
  obtain ⟨b, hb, hax, hsub⟩ := hs.dual.exists_Ioo_subset_of_isLUB
    (x := OrderDual.toDual x) hx ha
  exact ⟨b, hb, hax, fun _ h ↦ hsub ⟨h.2, h.1⟩⟩

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] {s : Set α}

/-- A nonempty bounded open preconnected set is the open interval `(sInf s, sSup s)`. -/
theorem IsPreconnected.eq_Ioo_csInf_csSup_of_isOpen (hs : IsPreconnected s) (ho : IsOpen s)
    (hne : s.Nonempty) (hb : BddBelow s) (ha : BddAbove s) : s = Ioo (sInf s) (sSup s) :=
  ((interior_maximal (subset_Icc_csInf_csSup hb ha) ho).trans_eq interior_Icc).antisymm
    (IsConnected.Ioo_csInf_csSup_subset ⟨hne, hs⟩ hb ha)

omit [NoMaxOrder α] in
/-- An open preconnected set bounded below but not above is the open ray `(sInf s, ∞)`. -/
theorem IsPreconnected.eq_Ioi_csInf_of_isOpen (hs : IsPreconnected s) (ho : IsOpen s)
    (hb : BddBelow s) (ha : ¬BddAbove s) : s = Ioi (sInf s) :=
  ((interior_maximal (fun _ hx => csInf_le hb hx) ho).trans_eq interior_Ici).antisymm
    (hs.Ioi_csInf_subset hb ha)

omit [NoMinOrder α] in
/-- An open preconnected set bounded above but not below is the open ray `(-∞, sSup s)`. -/
theorem IsPreconnected.eq_Iio_csSup_of_isOpen (hs : IsPreconnected s) (ho : IsOpen s)
    (hb : ¬BddBelow s) (ha : BddAbove s) : s = Iio (sSup s) :=
  ((interior_maximal (fun _ hx => le_csSup ha hx) ho).trans_eq interior_Iic).antisymm
    (hs.Iio_csSup_subset hb ha)
