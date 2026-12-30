/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Topology.Connected.Unicoherent.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Convex.PathConnected

/-!
# Convex sets are unicoherent and the circle is not

A nonempty convex set in a real topological vector space is unicoherent, because it is contractible
and locally path-connected. The circle is connected and locally path-connected but not unicoherent:
its closed upper and lower half-circles are connected and cover it, and they meet in the two points
`1` and `-1`. So unicoherence does not follow from connectedness, even for a compact manifold.

## Main statements

* `Convex.unicoherentSpace`: a nonempty convex set in a real topological vector space is
  unicoherent.
* `TauCeti.not_unicoherentSpace_circle`: the circle is not unicoherent.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §46, X
* The results of this file are adapted from an earlier Lean development by Paulo Duarte.

## Tags

unicoherent, convex, circle
-/

public section

open Set

/-- A nonempty convex set in a real topological vector space is unicoherent. The space need not be
locally convex or Hausdorff. -/
theorem Convex.unicoherentSpace {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) :
    TauCeti.UnicoherentSpace s := by
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  have := hs.contractibleSpace hne
  have := hs.locallyPathConnectedSpace'
  infer_instance

namespace TauCeti

/-! Instance search finds that the real line and the complex plane are unicoherent. -/

example : UnicoherentSpace ℝ := inferInstance

example : UnicoherentSpace ℂ := inferInstance

/-- The circle is not unicoherent: the two closed arcs between `1` and `-1` are connected and cover
it, but they meet only in `1` and `-1`. -/
theorem not_unicoherentSpace_circle : ¬ UnicoherentSpace Circle := by
  intro _
  have h : (1 : Circle) ≠ -1 := (Circle.neg_ne_self 1).symm
  -- The two arcs are the ranges of Mathlib's paths `Circle.path 1 (-1)` and `Circle.path (-1) 1`.
  have hst := (isPreconnected_range (Circle.path 1 (-1)).continuous).inter_of_union_eq_univ
    (isPreconnected_range (Circle.path (-1) 1).continuous)
    (isCompact_range (Circle.path 1 (-1)).continuous).isClosed
    (isCompact_range (Circle.path (-1) 1).continuous).isClosed
    (Circle.range_path_union_range_path h)
  rw [Circle.range_path_inter_range_path h] at hst
  exact hst.infinite_of_nontrivial (nontrivial_pair h) (toFinite _)

end TauCeti
