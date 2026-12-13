/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Geodesically convex sets

A set `C` of a pseudometric space is *geodesically convex* when it contains, for any two of its
points `x, y`, every geodesic segment from `x` to `y` on the parameter interval `[0, 1]`. This is
the metric counterpart of Mathlib's `Convex ℝ`, which needs a vector space: in a real seminormed
space every geodesically convex set is convex, because affine segments are geodesic segments, and
in a strictly convex real normed space the two notions agree, because there every geodesic segment
is affine. Without strict convexity a convex set need not be geodesically convex: in `ℝ²` with the
sup norm the segment from `(0, 0)` to `(2, 0)` is convex, but a geodesic segment between its ends
passes through `(1, 1)`.

Geodesically convex sets are the natural domains for minimizing convex functions on geodesic
spaces, such as distance functions and barycentric energies in CAT(0) spaces. In a geodesic space
a geodesically convex set contains a midpoint of any two of its points
(`TauCeti.IsGeodesicallyConvexSet.exists_dist_eq_half`), which is what midpoint convexity
arguments use.

## Main definitions

* `TauCeti.IsGeodesicallyConvexSet C`: every geodesic segment between two points of `C` stays in
  `C` on `[0, 1]`.

## Main results

* `TauCeti.IsGeodesicallyConvexSet.exists_dist_eq_half`: in a geodesic space, two points of a
  geodesically convex set have a metric midpoint in the set.
* `TauCeti.isGeodesicallyConvexSet_iInter`, `TauCeti.isGeodesicallyConvexSet_sInter`: geodesic
  convexity is stable under intersections.
* `TauCeti.IsGeodesicallyConvexSet.convex`: in a real seminormed space a geodesically convex set
  is convex.
* `TauCeti.isGeodesicallyConvexSet_iff_convex`: in a strictly convex real normed space geodesic
  convexity is convexity.

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat Kernels
  and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003), 357--390;
  Def 1.4.
-/

public section

open Set

namespace TauCeti

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] {C D : Set X} {γ : ℝ → X} {x y : X} {t : ℝ}

/-- A set `C` is *geodesically convex* when, for any two points `x, y ∈ C`, every geodesic segment
`γ` from `x` to `y` satisfies `γ t ∈ C` for `t ∈ [0, 1]` (Sturm, Def 1.4). -/
def IsGeodesicallyConvexSet (C : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃γ : ℝ → X⦄, IsGeodesicSegment γ x y →
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C

/-- The defining condition of a geodesically convex set. -/
theorem isGeodesicallyConvexSet_def :
    IsGeodesicallyConvexSet C ↔ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃γ : ℝ → X⦄,
      IsGeodesicSegment γ x y → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C :=
  Iff.rfl

/-- A geodesic segment between two points of a geodesically convex set stays in the set on
`[0, 1]`. -/
theorem IsGeodesicallyConvexSet.apply_mem (hC : IsGeodesicallyConvexSet C) (hx : x ∈ C)
    (hy : y ∈ C) (hγ : IsGeodesicSegment γ x y) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ C :=
  hC hx hy hγ t ht

/-- In a geodesic space two points of a geodesically convex set have a metric midpoint in the
set: a point `m ∈ C` with `d(x, m) = d(m, y) = d(x, y) / 2`. -/
theorem IsGeodesicallyConvexSet.exists_dist_eq_half [IsGeodesicSpace X]
    (hC : IsGeodesicallyConvexSet C) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ m ∈ C, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  have ht : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨γ 2⁻¹, hC.apply_mem hx hy hγ ht, ?_, ?_⟩
  · rw [hγ.dist_source_apply ht]
    ring
  · rw [hγ.dist_apply_target ht]
    ring

/-- The empty set is geodesically convex. -/
@[simp]
theorem isGeodesicallyConvexSet_empty : IsGeodesicallyConvexSet (∅ : Set X) :=
  fun _ hx ↦ hx.elim

/-- The whole space is geodesically convex. -/
@[simp]
theorem isGeodesicallyConvexSet_univ : IsGeodesicallyConvexSet (univ : Set X) :=
  fun _ _ _ _ _ _ _ _ ↦ mem_univ _

/-- The intersection of two geodesically convex sets is geodesically convex. -/
theorem IsGeodesicallyConvexSet.inter (hC : IsGeodesicallyConvexSet C)
    (hD : IsGeodesicallyConvexSet D) : IsGeodesicallyConvexSet (C ∩ D) :=
  fun _ hx _ hy _ hγ t ht ↦ ⟨hC hx.1 hy.1 hγ t ht, hD hx.2 hy.2 hγ t ht⟩

/-- The intersection of a family of geodesically convex sets is geodesically convex. -/
theorem isGeodesicallyConvexSet_iInter {ι : Sort*} {C : ι → Set X}
    (h : ∀ i, IsGeodesicallyConvexSet (C i)) : IsGeodesicallyConvexSet (⋂ i, C i) :=
  fun _ hx _ hy _ hγ t ht ↦ mem_iInter.2 fun i ↦
    h i (mem_iInter.1 hx i) (mem_iInter.1 hy i) hγ t ht

/-- The intersection of a set of geodesically convex sets is geodesically convex. -/
theorem isGeodesicallyConvexSet_sInter {S : Set (Set X)}
    (h : ∀ C ∈ S, IsGeodesicallyConvexSet C) : IsGeodesicallyConvexSet (⋂₀ S) :=
  fun _ hx _ hy _ hγ t ht ↦ fun C hC ↦ h C hC (hx C hC) (hy C hC) hγ t ht

end PseudoMetricSpace

section Normed

/-- In a real seminormed space a geodesically convex set is convex: the affine segment between two
points is a geodesic segment. -/
theorem IsGeodesicallyConvexSet.convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsGeodesicallyConvexSet C) : Convex ℝ C :=
  convex_iff_segment_subset.2 fun x hx y hy ↦ by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    exact hC.apply_mem hx hy (isGeodesicSegment_lineMap x y) ht

/-- In a strictly convex real normed space a set is geodesically convex if and only if it is
convex, since every geodesic segment is affine there. Strict convexity is needed: in `ℝ²` with the
sup norm the segment from `(0, 0)` to `(2, 0)` is convex, but not geodesically convex. -/
theorem isGeodesicallyConvexSet_iff_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {C : Set E} : IsGeodesicallyConvexSet C ↔ Convex ℝ C :=
  ⟨IsGeodesicallyConvexSet.convex, fun hC _ hx _ hy _ hγ _ ht ↦
    (hγ.eq_lineMap ht).symm ▸ hC.lineMap_mem hx hy ht⟩

end Normed

end TauCeti
