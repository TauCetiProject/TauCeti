/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Basic facts about continuous maps

For a nontrivial space `Y`, the space `C(X, Y)` of continuous maps is a subsingleton exactly when
`X` is empty (`TauCeti.subsingleton_continuousMap_iff_isEmpty`). In particular, for a nontrivial
topological ring `R`, the ring `C(X, R)` is the zero ring exactly when `X` is empty. Also records
`ContinuousMap.inclusion_rfl`.
-/

public section

namespace TauCeti

/-- For a nontrivial space `Y`, the continuous maps `X → Y` form a subsingleton exactly when `X` is
empty. -/
@[simp]
theorem subsingleton_continuousMap_iff_isEmpty {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nontrivial Y] : Subsingleton C(X, Y) ↔ IsEmpty X :=
  ⟨fun _ ↦ not_nonempty_iff.1 fun _ ↦ not_nontrivial C(X, Y) inferInstance,
    fun _ ↦ inferInstance⟩

end TauCeti

namespace ContinuousMap

/-- The continuous inclusion of a set into itself is the identity continuous map. -/
@[simp]
lemma inclusion_rfl {X : Type*} [TopologicalSpace X] {s : Set X} :
    ContinuousMap.inclusion (le_refl s) = ContinuousMap.id s := by
  ext; rfl

end ContinuousMap
