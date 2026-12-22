/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen

/-!
# Precomposition with the maps of a continuous family

Let `F : T × Z → X` be a continuous family of maps `Z → X`, such that `(T, C(Z, X))` is a locally
compact pair, for instance over a locally compact space `T`. Precomposition with these maps,
`(t, f) ↦ f ∘ F (t, ·)`, is continuous from `T × C(X, Y)` to `C(Z, Y)`, for the compact-open
topologies. The composition map `C(X, Y) × C(Z, X) → C(Z, Y)` need not be continuous when `X` is not
locally compact. For a homotopy `F` this shows that homotopic maps induce homotopic maps on spaces
of maps, without assumptions on the spaces.

## Main results

* `ContinuousMap.continuous_comp_curry`: the continuity of `(t, f) ↦ f ∘ F (t, ·)`.
-/

public section

namespace ContinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Precomposition with the maps of a continuous family is continuous.** For a continuous family
`F : T × Z → X` of maps `Z → X`, the map `(t, f) ↦ f ∘ F (t, ·)` from `T × C(X, Y)` to `C(Z, Y)` is
continuous when `(T, C(Z, X))` is a locally compact pair, for instance when `T` is locally compact.
No hypothesis on `X` or `Z` alone is needed. -/
theorem continuous_comp_curry {T : Type*} [TopologicalSpace T] [LocallyCompactPair T C(Z, X)]
    (F : C(T × Z, X)) : Continuous fun x : T × C(X, Y) ↦ x.2.comp (F.curry x.1) := by
  simp_rw [continuous_iff_continuousAt, ContinuousAt, tendsto_nhds_compactOpen]
  rintro ⟨t, f⟩ C hC U hU H
  -- The point `t` has a compact neighbourhood `J` such that `f ∘ F` maps `J × C` into `U`. Then `F`
  -- maps `J × C` onto a compact set.
  obtain ⟨J, hJ, hJc, hJU⟩ := exists_mem_nhds_isCompact_mapsTo F.curry.continuous
    ((isOpen_setOfPred_mapsTo hC (hU.preimage f.continuous)).mem_nhds (x := F.curry t) H)
  refine Filter.eventually_of_mem (prod_mem_nhds hJ (eventually_mapsTo
    ((hJc.prod hC).image F.continuous) hU (by
      rintro _ ⟨⟨s, c⟩, ⟨hs, hc⟩, rfl⟩
      exact hJU hs hc))) ?_
  rintro ⟨s, g⟩ ⟨hs, hg⟩ c hc
  exact hg ⟨(s, c), ⟨hs, hc⟩, rfl⟩

end ContinuousMap
