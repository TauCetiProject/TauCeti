/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Inseparable

/-!
# Generalizing maps and closures

A map is *generalizing* when generalizations lift along it. For a continuous generalizing map, the
preimage of the closure of a point is the closure of the preimage of the point. For open maps,
`IsOpenMap.preimage_closure_eq_closure_preimage` gives this for every set.

## Main results

* `GeneralizingMap.preimage_closure_singleton`: the preimage of the closure of a point is the
  closure of its fibre.

## References

* The Stacks project, [Tag 0060](https://stacks.math.columbia.edu/tag/0060).
-/

public section

/-- For a continuous generalizing map, the preimage of the closure of a point is the closure of the
fibre over that point. -/
theorem GeneralizingMap.preimage_closure_singleton {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : GeneralizingMap f) (hc : Continuous f) (y : Y) :
    f ⁻¹' closure {y} = closure (f ⁻¹' {y}) := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_)
    (closure_minimal (Set.preimage_mono subset_closure) (isClosed_closure.preimage hc))
  -- `GeneralizingMap f` says by definition that generalizations of `f z` lift along `f`.
  obtain ⟨z', hz', rfl⟩ := hf (specializes_iff_mem_closure.2 (Set.mem_preimage.1 hz))
  exact hz'.mem_closed isClosed_closure
    (subset_closure (Set.mem_preimage.2 (Set.mem_singleton _)))
