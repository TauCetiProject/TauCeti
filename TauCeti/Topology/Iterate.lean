/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Neighborhoods

/-!
# Limits of the iterates of a map

The iterates of a constant map are constant from the first one on, so they converge to its value
(`TauCeti.tendsto_iterate_of_forall_eq`). No separation or metric is needed.
-/

public section

open Filter Topology

namespace TauCeti

/-- If `f` takes the value `c` everywhere, then its iterates from any point converge to `c`. -/
theorem tendsto_iterate_of_forall_eq {X : Type*} [TopologicalSpace X] {f : X → X} {c : X}
    (hf : ∀ x, f x = c) (x : X) : Tendsto (fun n ↦ f^[n] x) atTop (𝓝 c) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply', hf]

end TauCeti
