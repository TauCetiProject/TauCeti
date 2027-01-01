/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Length.GeodesicallyConvex

/-!
# Midpoints fixed by isometries

An isometry exchanging two points sends a metric midpoint to a midpoint of the same pair.
If the midpoint is unique, the isometry fixes it. Applying this to a point and its image gives a
fixed point for an involutive isometry of a nonempty geodesic space with unique midpoints.

## References

The midpoint argument is motivated by
[`IsFuchsianPolygonSide.involution_fixed_interior`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Fuchsian/FundamentalDomain/Side/PolygonSelfPairedSides.lean#L114-L146)
in `shuxuezhuyi/lean-low-dimensional-topology`, released under the
[Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open TauCeti

namespace Isometry

variable {X : Type*} [PseudoMetricSpace X] {f : X → X} {x y m : X}

/-- An isometry exchanging `x` and `y` fixes their unique metric midpoint `m`. -/
theorem isFixedPt_of_midpoint (hf : Isometry f) (hxy : f x = y) (hyx : f y = x)
    (hxm : dist x m = dist x y / 2) (hmy : dist m y = dist x y / 2)
    (hunique : Set.Subsingleton {z : X | dist x z = dist x y / 2 ∧ dist z y = dist x y / 2}) :
    Function.IsFixedPt f m := by
  refine hunique ⟨?_, ?_⟩ ⟨hxm, hmy⟩
  · simpa only [hyx, dist_comm y m, hmy] using hf.dist_eq y m
  · simpa only [hxy, dist_comm m x, hxm] using hf.dist_eq m x

/-- An involutive isometry of a nonempty geodesic space with unique metric midpoints has a
fixed point. -/
theorem exists_isFixedPt_of_involutive [IsGeodesicSpace X] [Nonempty X] (hf : Isometry f)
    (hinv : Function.Involutive f)
    (hunique : ∀ x y : X, Set.Subsingleton
      {z : X | dist x z = dist x y / 2 ∧ dist z y = dist x y / 2}) :
    ∃ m, Function.IsFixedPt f m := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨m, -, hxm, hmy⟩ :=
    isGeodesicallyConvexSet_univ.exists_dist_eq_half (Set.mem_univ x) (Set.mem_univ (f x))
  exact ⟨m, hf.isFixedPt_of_midpoint rfl (hinv x) hxm hmy (hunique x (f x))⟩

end Isometry
