/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Basic

/-!
# Iterates of open maps

Every iterate `f^[n]` of an open map `f` is an open map (`IsOpenMap.iterate`), the open-map
counterpart of Mathlib's `Continuous.iterate`.
-/

public section

variable {X : Type*} [TopologicalSpace X]

/-- Every iterate `f^[n]` of an open map `f` is an open map. -/
theorem IsOpenMap.iterate {f : X → X} (h : IsOpenMap f) (n : ℕ) : IsOpenMap f^[n] :=
  Nat.recOn n IsOpenMap.id fun _ ihn ↦ ihn.comp h
