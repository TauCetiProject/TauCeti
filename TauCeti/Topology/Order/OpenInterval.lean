/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.IntermediateValue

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

In a locally connected linear order, a preconnected set inside an open set `U` lies in an open
order-connected set inside `U`, the connected component of `U` containing it
(`IsPreconnected.exists_isOpen_ordConnected_between`).

In `ℝ` the bounded and unbounded cases combine: a nonempty open order-connected set is the set of
real numbers strictly between two extended real numbers `a < b`
(`Set.OrdConnected.exists_ereal_eq_of_isOpen`).

In a densely ordered conditionally complete linear order, local connectedness is automatic
(`TauCeti.locallyConnectedSpace_of_denselyOrdered`).
-/

public section

open Filter Set
open scoped Topology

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

/-- In a locally connected linear order, a preconnected set `s` inside an open set `U` lies in an
open order-connected set `J ⊆ U`: the connected component of `U` containing `s`. For instance, a
continuous function that does not vanish on `[l, r]` does not vanish on an open interval around
it. -/
theorem IsPreconnected.exists_isOpen_ordConnected_between {β : Type*} [LinearOrder β]
    [TopologicalSpace β] [OrderClosedTopology β] [LocallyConnectedSpace β] {s U : Set β}
    (hs : IsPreconnected s) (hU : IsOpen U) (hsU : s ⊆ U) :
    ∃ J : Set β, IsOpen J ∧ J.OrdConnected ∧ s ⊆ J ∧ J ⊆ U := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, isOpen_empty, ordConnected_empty, empty_subset _, empty_subset _⟩
  exact ⟨_, hU.connectedComponentIn (x := x),
    isPreconnected_connectedComponentIn.ordConnected, hs.subset_connectedComponentIn hx hsU,
    connectedComponentIn_subset _ _⟩

/-- A nonempty open order-connected set of `ℝ` is the set of real numbers strictly between two
extended real numbers. -/
theorem Set.OrdConnected.exists_ereal_eq_of_isOpen {s : Set ℝ} (hs : s.OrdConnected)
    (ho : IsOpen s) (hne : s.Nonempty) :
    ∃ a b : EReal, a < b ∧ s = {x : ℝ | a < x ∧ (x : EReal) < b} := by
  have hlt : ∀ x ∈ s, (⨅ y ∈ s, (y : EReal)) < x ∧ (x : EReal) < ⨆ y ∈ s, (y : EReal) := by
    intro x hx
    have hnhds : ∀ᶠ y in 𝓝 x, y ∈ s := ho.mem_nhds hx
    obtain ⟨y, hyx, hy⟩ := ((hnhds.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Iio x))).exists
    obtain ⟨z, hxz, hz⟩ := ((hnhds.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi x))).exists
    exact ⟨(iInf₂_le y hyx).trans_lt (EReal.coe_lt_coe_iff.2 hy),
      (EReal.coe_lt_coe_iff.2 hz).trans_le
        (le_iSup₂ (f := fun (w : ℝ) (_ : w ∈ s) ↦ (w : EReal)) z hxz)⟩
  obtain ⟨x, hx⟩ := hne
  refine ⟨_, _, (hlt x hx).1.trans (hlt x hx).2, Subset.antisymm hlt fun y hy ↦ ?_⟩
  obtain ⟨u, hu, huy⟩ := by simpa only [iInf_lt_iff, exists_prop] using hy.1
  obtain ⟨v, hv, hyv⟩ := by simpa only [lt_iSup_iff, exists_prop] using hy.2
  exact hs.out hu hv ⟨(EReal.coe_lt_coe_iff.1 huy).le, (EReal.coe_lt_coe_iff.1 hyv).le⟩

namespace TauCeti

omit [NoMinOrder α] [NoMaxOrder α] in
/-- In a densely ordered conditionally complete linear order, local connectedness is automatic:
every neighbourhood of a point `x` contains a closed interval that is itself a neighbourhood of
`x`, and closed intervals are preconnected. The instance has low priority so that more specific
instances are preferred. -/
instance (priority := 50) locallyConnectedSpace_of_denselyOrdered : LocallyConnectedSpace α :=
  locallyConnectedSpace_iff_connected_subsets.2 fun _ _ hU =>
    let ⟨b, c, _, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds hU
    ⟨Icc b c, hn, isPreconnected_Icc, hs⟩

end TauCeti
