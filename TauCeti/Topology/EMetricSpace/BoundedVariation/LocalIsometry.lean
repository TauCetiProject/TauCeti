/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.UnitInterval

/-!
# Variation of paths composed with local isometries

`eVariationOn.edist_endpoints_le_comp_of_isometry_ball` bounds the distance
between the ends of a continuous path by the extended variation of its projection under a
map that is isometric on a ball around every point. A subdivision subordinate to the
isometry neighborhoods lets the endpoint triangle inequality use only distances preserved
by the projection.

The analogous covering-lift bound in lean-low-dimensional-topology is distributed under
Apache 2.0.
[RectifiableLiftBounds.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/RectifiableLiftBounds.lean#L67)
-/

public section

open Metric Set
open scoped unitInterval

/-- A continuous path's endpoint distance is at most the extended variation of its
composition with a map that is isometric on a positive-radius ball about every point. -/
theorem eVariationOn.edist_endpoints_le_comp_of_isometry_ball
    {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y] {f : I → X} (hf : Continuous f)
    {q : X → Y} (hq : ∀ x : X, ∃ r > 0, Isometry ((ball x r).domRestrict q)) :
    edist (f 0) (f 1) ≤ eVariationOn (q ∘ f) univ := by
  choose r hr hiso using hq
  obtain ⟨partition, hzero, hmono, ⟨n, hone⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun x : X ↦ (isOpen_ball (x := x) (ε := r x)).preimage hf)
      (fun t _ ↦ mem_iUnion.mpr ⟨f t, mem_ball_self (hr _)⟩)
  calc
    edist (f 0) (f 1) ≤
        ∑ i ∈ Finset.range n, edist (f (partition (i + 1))) (f (partition i)) := by
      simpa only [Function.comp_apply, hzero, hone n le_rfl, edist_comm] using
        edist_le_range_sum_edist (f ∘ partition) n
    _ = ∑ i ∈ Finset.range n,
        edist ((q ∘ f) (partition (i + 1))) ((q ∘ f) (partition i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨x, hx⟩ := hsub i
      have hi : f (partition i) ∈ ball x (r x) := hx ⟨le_rfl, hmono (Nat.le_succ i)⟩
      have hj : f (partition (i + 1)) ∈ ball x (r x) := hx ⟨hmono (Nat.le_succ i), le_rfl⟩
      exact (hiso x ⟨_, hj⟩ ⟨_, hi⟩).symm
    _ ≤ eVariationOn (q ∘ f) univ := eVariationOn.sum_le hmono fun _ ↦ mem_univ _
