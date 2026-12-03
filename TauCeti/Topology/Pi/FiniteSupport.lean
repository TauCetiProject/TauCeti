/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Finitely supported functions are dense in a product

In the product topology on `ι → M`, the functions with finite support are dense, whatever the
index type `ι` (`TauCeti.dense_setOf_support_finite`).
-/

public section

namespace TauCeti

/-- The finitely supported functions are dense in `ι → M` with the product topology. -/
theorem dense_setOf_support_finite {ι M : Type*} [Zero M] [TopologicalSpace M] :
    Dense {x : ι → M | x.support.Finite} := by
  classical
  intro x
  -- `x` is the limit of its truncations to the finite sets `s`, along `Filter.atTop`.
  refine mem_closure_of_tendsto (f := fun (s : Finset ι) i ↦ if i ∈ s then x i else 0)
    (b := Filter.atTop) (tendsto_pi_nhds.2 fun i ↦ tendsto_nhds_of_eventually_eq ?_)
    (Filter.Eventually.of_forall fun s ↦ s.finite_toSet.subset fun i hi ↦ ?_)
  · filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
    simp [Finset.singleton_subset_iff.1 hs]
  · by_contra h
    simp_all

end TauCeti
