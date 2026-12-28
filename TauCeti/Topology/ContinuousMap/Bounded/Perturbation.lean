/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.NhdsSet
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Small bounded perturbations of a map with values in a compact set

A map `w` with values in a compact set `K` keeps its values in a given neighbourhood `U` of `K`
under small bounded continuous perturbations: `w + f` takes values in `U` for all `f` near `0` in
the supremum norm (`BoundedContinuousFunction.eventually_forall_add_mem`). The map `w` need not be
continuous. The statement transfers to any space of functions with a continuous linear map to the
bounded continuous functions, such as a Sobolev space above the critical exponent, by composing with
that map; there it says that a condition which holds near `K` persists for the nearby maps `w + ξ`.
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

/-- If `w` has values in the compact set `K` and `U` is a neighbourhood of `K`, then `w + f` has
values in `U` for every bounded continuous function `f` close enough to zero. -/
theorem eventually_forall_add_mem {α E : Type*} [TopologicalSpace α] [SeminormedAddCommGroup E]
    {w : α → E} {K U : Set E} (hK : IsCompact K) (hw : ∀ z, w z ∈ K) (hU : U ∈ 𝓝ˢ K) :
    ∀ᶠ f : α →ᵇ E in 𝓝 0, ∀ z, w z + f z ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := (hasBasis_nhdsSet_thickening hK).mem_iff.1 hU
  filter_upwards [ball_mem_nhds (0 : α →ᵇ E) hδ] with f hf z
  refine hδU (mem_thickening_iff.2 ⟨w z, hw z, ?_⟩)
  rw [dist_eq_norm, add_sub_cancel_left]
  exact (f.norm_coe_le_norm z).trans_lt (mem_ball_zero_iff.1 hf)

end BoundedContinuousFunction
