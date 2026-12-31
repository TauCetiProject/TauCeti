/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.ContinuousMap.Defs

/-!
# Multiplication as a continuous map

`TauCeti.mulMap G` bundles continuous multiplication on a topological magma as a map
`G × G → G`.
-/

public section

namespace TauCeti

variable (G : Type*) [Mul G] [TopologicalSpace G] [ContinuousMul G]

/-- The multiplication of a topological magma as a continuous map `G × G → G`. -/
def mulMap : C(G × G, G) := ⟨fun x ↦ x.1 * x.2, continuous_mul⟩

@[simp]
theorem mulMap_apply (x : G × G) : mulMap G x = x.1 * x.2 :=
  (rfl)

end TauCeti
