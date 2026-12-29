/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-!
# Compactly supported functions as bounded continuous functions

Mathlib's `ofCompactSupport` views a continuous function with compact support as a bounded
continuous function. This file records that its underlying function is the original one
(`BoundedContinuousFunction.coe_ofCompactSupport`).
-/

public section

namespace BoundedContinuousFunction

variable {X γ : Type*} [TopologicalSpace X] [NonUnitalNormedRing γ]

/-- The bounded continuous function built from a compactly supported continuous function `g` is
`g` itself. -/
@[simp]
theorem coe_ofCompactSupport (g : X → γ) (hg₁ : Continuous g) (hg₂ : HasCompactSupport g) :
    ⇑(ofCompactSupport g hg₁ hg₂) = g :=
  rfl

end BoundedContinuousFunction
