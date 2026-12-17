/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval

/-!
# Stopping a continuous path

`TauCeti.stopAt a` holds a path constant after time `a`. For fixed `a`, this operation is
continuous in the compact-open topology by `TauCeti.continuous_stopAt`.
-/

public section

open unitInterval

namespace TauCeti

/-- The path `f` **stopped at time `a`**: `t ↦ f (min t a)`. -/
noncomputable def stopAt {α : Type*} [TopologicalSpace α] (a : I) (f : C(I, α)) : C(I, α) :=
  f.comp ⟨fun t ↦ min t a, continuous_id.min continuous_const⟩

@[simp]
theorem stopAt_apply {α : Type*} [TopologicalSpace α] (a : I) (f : C(I, α)) (t : I) :
    stopAt a f t = f (min t a) := (rfl)

/-- Stopping at a fixed time is continuous for the compact-open topology. -/
@[fun_prop]
theorem continuous_stopAt {α : Type*} [TopologicalSpace α] (a : I) :
    Continuous (stopAt (α := α) a) :=
  ContinuousMap.continuous_precomp _

end TauCeti
