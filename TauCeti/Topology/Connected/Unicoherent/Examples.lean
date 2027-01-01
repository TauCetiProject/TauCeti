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
import TauCeti.Topology.Homeomorph.CompactQuotient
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
two points. The circle is also the union of an increasing sequence of closed arcs, the images of the
intervals `[-π + 1 / (n + 1), π]` under the exponential map. So the union of an increasing sequence
of unicoherent, locally connected subspaces need not be unicoherent when they are not open.

## Main statements

* `Convex.unicoherentSpace`: a nonempty convex set in a real topological vector space is
  unicoherent.
* `TauCeti.IsArcBetween.unicoherentSpace`: an arc that is Hausdorff as a subspace is unicoherent.
* `TauCeti.not_unicoherentSpace_circle`: the circle is not unicoherent.
* `TauCeti.exists_isClosed_unicoherentSpace_union_eq_univ_circle`: the circle is the union of two
  closed subsets, unicoherent and locally connected as subspaces, which meet in two points.
* `TauCeti.exists_monotone_unicoherentSpace_iUnion_eq_univ_circle`: the circle is the union of an
  increasing sequence of subsets, unicoherent and locally connected as subspaces.

## References

* K. Kuratowski, _Topology_, Volume II, Academic Press, 1968, §46, X
* The results of this file are adapted from an earlier Lean development by Paulo Duarte.

## Tags

unicoherent, convex, circle
-/

public section

open Real Set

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

/-- The circle is the union of an increasing sequence of subsets, unicoherent and locally connected
as subspaces. Since the circle is not unicoherent, the hypothesis in
`TauCeti.UnicoherentSpace.of_directed_iUnion` that the sets are open cannot be dropped. -/
theorem exists_monotone_unicoherentSpace_iUnion_eq_univ_circle :
    ∃ s : ℕ → Set Circle, Monotone s ∧ ⋃ n, s n = univ ∧
      ∀ n, UnicoherentSpace (s n) ∧ LocallyConnectedSpace (s n) := by
  refine ⟨fun n ↦ Circle.exp '' Icc (-π + 1 / (n + 1)) π, fun m n hmn ↦ ?_, ?_, fun n ↦ ?_⟩
  · have := Nat.one_div_le_one_div (α := ℝ) hmn
    exact image_mono (Icc_subset_Icc_left (by gcongr))
  · refine univ_subset_iff.1 fun z hz ↦ ?_
    obtain ⟨t, ht, rfl⟩ := Circle.surjOn_exp_neg_pi_pi hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_lt_iff_pos_add.1 ht.1)
    exact mem_iUnion.2 ⟨n, mem_image_of_mem _ ⟨by linarith, ht.2⟩⟩
  · have hpos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    have hle : (1 : ℝ) / (n + 1) ≤ 1 := div_le_self zero_le_one (by simp)
    have hI : Convex ℝ (Icc (-π + 1 / (n + 1)) π) := convex_Icc _ _
    have := hI.unicoherentSpace (nonempty_Icc.2 (by linarith [two_le_pi]))
    have := hI.locallyPathConnectedSpace'
    let e := isCompact_Icc.imageHomeomorph Circle.exp.continuous.continuousOn
      (Circle.exp_injOn_Icc (a := -π + 1 / (n + 1)) (b := π) (by linarith))
    exact ⟨e.unicoherentSpace, e.symm.locallyConnectedSpace⟩

end TauCeti
