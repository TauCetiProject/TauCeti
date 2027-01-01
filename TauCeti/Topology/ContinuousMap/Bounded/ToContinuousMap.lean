/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Forgetting boundedness

Forgetting that a bounded continuous function is bounded,
`BoundedContinuousFunction.toContinuousMap`, is injective
(`BoundedContinuousFunction.toContinuousMap_injective`), and continuous from the uniform topology to
the compact-open topology (`BoundedContinuousFunction.continuous_toContinuousMap`).
-/

public section

namespace BoundedContinuousFunction

variable {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]

/-- A bounded continuous function is determined by its underlying continuous map. -/
theorem toContinuousMap_injective : Function.Injective (toContinuousMap : (α →ᵇ β) → C(α, β)) :=
  fun _ _ h ↦ ext fun x ↦ congr($h x)

/-- Forgetting boundedness is continuous from the uniform topology on bounded continuous functions
to the compact-open topology on continuous maps. -/
@[fun_prop]
theorem continuous_toContinuousMap : Continuous (toContinuousMap : (α →ᵇ β) → C(α, β)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ ContinuousEval.continuous_eval

end BoundedContinuousFunction
