/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.StoneCech

/-!
# The space of ultrafilters

The neighbourhoods of an ultrafilter `U` in the space of ultrafilters on `I` pull back along
`pure : I → Ultrafilter I` to `U` itself (`Ultrafilter.comap_pure_nhds`). In particular, the indices
whose principal ultrafilter lies in an open set containing `U` form a set of `U`
(`Ultrafilter.setOf_pure_mem_mem`).
-/

public section

open Filter Topology

/-- The neighbourhoods of an ultrafilter `U` pull back along `pure` to `U` itself. -/
@[simp]
theorem Ultrafilter.comap_pure_nhds {I : Type*} (U : Ultrafilter I) :
    Filter.comap (pure : I → Ultrafilter I) (𝓝 U) = (U : Filter I) :=
  le_antisymm (ultrafilter_comap_pure_nhds U) U.tendsto_pure_self.le_comap

/-- If an open set `s` of ultrafilters contains `U`, then the indices whose principal ultrafilter
lies in `s` form a set of `U`. -/
theorem Ultrafilter.setOf_pure_mem_mem {I : Type*} {U : Ultrafilter I} {s : Set (Ultrafilter I)}
    (hs : IsOpen s) (hU : U ∈ s) : {i : I | (pure i : Ultrafilter I) ∈ s} ∈ U :=
  U.tendsto_pure_self (hs.mem_nhds hU)
