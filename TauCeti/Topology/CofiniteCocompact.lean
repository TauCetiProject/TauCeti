/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Families of points that leave every compact set

A family of points `a : ι → X` with `a → ∞`, that is, such that every compact set contains `aᵢ` for
finitely many `i` only, has closed range if `X` is Hausdorff and compactly coherent, for instance
locally compact (`Filter.Tendsto.isClosed_range_of_cofinite_cocompact`).
-/

public section

open Filter Set Topology

/-- The range of a family of points that tends to infinity along the cofinite filter is closed. -/
theorem Filter.Tendsto.isClosed_range_of_cofinite_cocompact {ι X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactlyCoherentSpace X] {a : ι → X} (ha : Tendsto a cofinite (cocompact X)) :
    IsClosed (range a) := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact (isProperMap_iff_tendsto_cocompact.2
    ⟨continuous_of_discreteTopology, by rwa [cocompact_eq_cofinite]⟩).isClosedMap.isClosed_range
