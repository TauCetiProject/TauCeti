/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.T5

/-!
# Open preconnected sets are open intervals

In a densely ordered conditionally complete linear order without endpoints, such as `ℝ`, a
preconnected set is an interval with endpoints `sInf s` and `sSup s`
(`IsPreconnected.mem_intervals`). When the set is also open, the endpoints it contains lie in its
interior, so it is an open interval:

* `IsPreconnected.eq_Ioo_csInf_csSup_of_isOpen`: a nonempty bounded one is `(sInf s, sSup s)`;
* `IsPreconnected.eq_Ioi_csInf_of_isOpen`: one bounded below but not above is `(sInf s, ∞)`;
* `IsPreconnected.eq_Iio_csSup_of_isOpen`: one bounded above but not below is `(-∞, sSup s)`.

An unbounded preconnected set is the whole space (`IsPreconnected.eq_univ_of_unbounded`).

In any linear order with the order topology, the order-connected components of an open set are
open (`IsOpen.ordConnectedComponent`).
-/

public section

open Set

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

/-- In a linear order with the order topology, every order-connected component of an open set is
open. -/
theorem IsOpen.ordConnectedComponent {β : Type*} [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] {U : Set β} (hU : IsOpen U) (x : β) : IsOpen (ordConnectedComponent U x) :=
  isOpen_iff_mem_nhds.2 fun y hy ↦ by
    rw [ordConnectedComponent_eq (mem_ordConnectedComponent.1 hy)]
    exact ordConnectedComponent_mem_nhds.2 (hU.mem_nhds (ordConnectedComponent_subset hy))
