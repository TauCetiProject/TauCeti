/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Post-composing a trivialization with a homeomorphism of the base

Mathlib's `Bundle.Trivialization.homeomorphComp` transports a trivialization `e` of
`proj : Z → B` along a homeomorphism `h : B ≃ₜ B'` to a trivialization of `h ∘ proj`, but states no
lemmas about it. This file records its base set and its value, so that users need not unfold the
definition.

These lemmas are kept apart from `TauCeti.Topology.FiberBundle.Trivialization`, which has many
transitive importers, so that adding them does not rebuild all of those.

## Main results

* `Bundle.Trivialization.homeomorphComp_baseSet`: the base set of `e.homeomorphComp h` is the
  preimage of that of `e` under `h.symm`.
* `Bundle.Trivialization.homeomorphComp_apply`: `e.homeomorphComp h` sends `p` to
  `(h (e p).1, (e p).2)`.
-/

public section

namespace Bundle.Trivialization

variable {B B' F Z : Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace F]
  [TopologicalSpace Z] {proj : Z → B}

@[simp]
theorem homeomorphComp_baseSet (e : Trivialization F proj) (h : B ≃ₜ B') :
    (e.homeomorphComp h).baseSet = h.symm ⁻¹' e.baseSet :=
  (rfl)

@[simp]
theorem homeomorphComp_apply (e : Trivialization F proj) (h : B ≃ₜ B') (p : Z) :
    e.homeomorphComp h p = (h (e p).1, (e p).2) :=
  (rfl)

end Bundle.Trivialization
