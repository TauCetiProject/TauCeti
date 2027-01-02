/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.Basic

/-!
# The commuting square of a topological fibre product

For continuous maps `f : X → Y` and `g : Z → Y`, the bundled projections
`ContinuousMap.pullbackFst` and `ContinuousMap.pullbackSnd` of the fibre product `X ×_Y Z` satisfy
`f ∘ fst = g ∘ snd` as continuous maps.

## Main results

* `ContinuousMap.comp_pullbackFst_eq_comp_pullbackSnd`: the square of a fibre product commutes.
-/

public section

/-- The square of the fibre product of `f : C(X, Y)` and `g : C(Z, Y)` commutes. This is the bundled
form of `Function.pullback_comm_sq`. -/
theorem ContinuousMap.comp_pullbackFst_eq_comp_pullbackSnd {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Z, Y)) :
    f.comp (ContinuousMap.pullbackFst ⇑f ⇑g) = g.comp (ContinuousMap.pullbackSnd ⇑f ⇑g) :=
  DFunLike.coe_injective <| by simpa using Function.pullback_comm_sq ⇑f ⇑g
