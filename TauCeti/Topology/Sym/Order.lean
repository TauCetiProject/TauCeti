/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.OrderClosed
public import TauCeti.Topology.Sym.Basic
import TauCeti.Topology.Order.OrderStatistic

/-!
# Sorting an unordered tuple

For a linear order with closed order relation, the increasing enumeration of a multiset
varies continuously, even when entries coincide. On tuples each coordinate is an order
statistic, so continuity descends along the quotient map `Sym.ofFn`.
-/

public section

namespace Sym

/-- Listing the entries of an unordered tuple in nondecreasing order is continuous. -/
@[fun_prop]
theorem continuous_monotoneEquiv_symm (α : Type*) [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] (n : ℕ) : Continuous (monotoneEquiv α n).symm := by
  have h (z : Fin n → α) :
      ((monotoneEquiv α n).symm (ofFn z)).val = z ∘ Tuple.sort z := by
    refine ofFn_injOn_monotone ((monotoneEquiv α n).symm (ofFn z)).property
      (Tuple.monotone_sort z) ?_
    rw [ofFn_comp_perm]
    simpa only [monotoneEquiv_apply] using (monotoneEquiv α n).apply_symm_apply (ofFn z)
  rw [continuous_iff_comp_ofFn]
  have hc : Continuous (fun z : Fin n → α => ((monotoneEquiv α n).symm (ofFn z)).val) := by
    refine continuous_pi fun i => ?_
    refine (TauCeti.continuous_orderStatistic (α := α) i).congr fun z => ?_
    simp only [h, Function.comp_apply, TauCeti.orderStatistic_def]
  exact hc.subtype_mk fun z => ((monotoneEquiv α n).symm (ofFn z)).property

end Sym
