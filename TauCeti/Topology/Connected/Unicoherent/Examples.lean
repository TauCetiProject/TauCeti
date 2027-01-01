/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

public import TauCeti.Topology.Arc.Basic
public import TauCeti.Topology.Connected.Unicoherent.SimplyConnected
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Convex.PathConnected
import TauCeti.Topology.Path.Arc
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Convex sets are unicoherent and the circle is not

A nonempty convex set in a real topological vector space is unicoherent, because it is contractible
and locally path-connected. The circle is connected and locally path-connected but not unicoherent:
its closed upper and lower half-circles are connected and cover it, and they meet in the two points
`1` and `-1`. So unicoherence does not follow from connectedness, even for a compact manifold.

Arcs that are Hausdorff as subspaces are unicoherent. The two half-circles are such arcs, so a union
of two closed, unicoherent, locally connected subspaces need not be unicoherent when they meet in
two points.

## Main statements

* `Convex.unicoherentSpace`: a nonempty convex set in a real topological vector space is
  unicoherent.
* `TauCeti.IsArcBetween.unicoherentSpace`: an arc that is Hausdorff as a subspace is unicoherent.
* `TauCeti.not_unicoherentSpace_circle`: the circle is not unicoherent.
* `TauCeti.exists_isClosed_unicoherentSpace_union_eq_univ_circle`: the circle is the union of two
  closed subsets, unicoherent and locally connected as subspaces, which meet in two points.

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

/-- An arc that is Hausdorff as a subspace, for example any arc in a Hausdorff space, is
unicoherent. -/
theorem IsArcBetween.unicoherentSpace {X : Type*} [TopologicalSpace X] {x y : X} {σ : Set X}
    [T2Space σ] (h : IsArcBetween x y σ) : UnicoherentSpace σ := by
  obtain ⟨e, -⟩ := Path.exists_injective_path_range_eq_iff_exists_homeomorph.1
    (isArcBetween_iff.1 h)
  exact e.symm.unicoherentSpace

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

/-- The circle is the union of two closed subsets, unicoherent and locally connected as subspaces,
which meet in the two points `1` and `-1`. Since the circle is not unicoherent, the connected
intersection in `IsClosed.unicoherentSpace_of_union_eq_univ` cannot be dropped. -/
theorem exists_isClosed_unicoherentSpace_union_eq_univ_circle :
    ∃ A B : Set Circle, IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = {1, -1} ∧
      UnicoherentSpace A ∧ UnicoherentSpace B ∧ LocallyConnectedSpace A ∧
      LocallyConnectedSpace B := by
  have h : (1 : Circle) ≠ -1 := (Circle.neg_ne_self 1).symm
  have hA := isArcBetween_range (Circle.path_injective_of_ne h)
  have hB := isArcBetween_range (Circle.path_injective_of_ne h.symm)
  have := hA.locallyPathConnectedSpace
  have := hB.locallyPathConnectedSpace
  exact ⟨_, _, hA.isClosed, hB.isClosed, Circle.range_path_union_range_path h,
    Circle.range_path_inter_range_path h, hA.unicoherentSpace, hB.unicoherentSpace, inferInstance,
    inferInstance⟩

end TauCeti
