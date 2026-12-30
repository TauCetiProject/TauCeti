/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions

/-!
# Continuity of the extension of a function by another one

For `f : α → β` and `g : β → X`, the function `Function.extend f r g : β → X` depends continuously on
`r : α → X`, in the topologies of pointwise convergence.

## Main results

* `Function.continuous_extend`: the map `r ↦ Function.extend f r g` is continuous.
-/

public section

/-- The extension `Function.extend f r g` along `f` depends continuously on the function `r`, in the
topology of pointwise convergence. The map `f` need not be injective. -/
@[fun_prop]
theorem Function.continuous_extend {α β X : Type*} [TopologicalSpace X] (f : α → β) (g : β → X) :
    Continuous fun r : α → X ↦ Function.extend f r g := by
  classical
  refine continuous_pi fun b ↦ ?_
  by_cases hb : ∃ a, f a = b
  · simpa only [Function.extend_def, hb, dite_true] using continuous_apply _
  · simpa only [Function.extend_def, hb, dite_false] using continuous_const
