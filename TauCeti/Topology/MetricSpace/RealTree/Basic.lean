/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.GromovProduct
public import TauCeti.Topology.MetricSpace.Isometry.Path
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Topology.Separation.Connected
import TauCeti.GroupTheory.LambdaTree.MetricSpace
import TauCeti.Topology.Path.Basic

/-!
# Real trees, segments, most recent common ancestors and the four-point condition

A *real tree* is a nonempty metric space in which any two points `a, b` are joined by a unique
isometry `f : [0, d(a, b)] → T` from `a` to `b`, and in which every injective path from `a` to `b`
has the range of that isometry (Le Gall, Definition 2.1, without the compactness clause). This
file sets up real trees, their segments, the ancestral order of a rooted real tree and the
four-point condition satisfied by real trees.

## Main definitions

* `TauCeti.IsRealTree T`: `T` is a real tree.
* `TauCeti.treeSegment a b`: the points `x` with `d(a, x) + d(x, b) = d(a, b)`; in a real tree
  this is the segment `[[a, b]]`.
* `TauCeti.RealTree.IsAncestor ρ a b`: `a ∈ [[ρ, b]]`, the ancestral relation of the tree rooted
  at `ρ`.
* `TauCeti.FourPointCondition X`: `d(x, y) + d(z, w) ≤ max (d(x, z) + d(y, w)) (d(x, w) + d(y, z))`
  for all `x, y, z, w`.

## Main results

* `IsometryEquiv.isRealTree_iff`: being a real tree is invariant under isometric equivalence.
* `Isometry.dist_apply_of_apply_zero` and `Isometry.range_subset_treeSegment`: in every
  pseudometric space, an isometry `f : [0, d(a, b)] → X` from `a` to `b` sends `s` to a point of
  `treeSegment a b` at distance `s` from `a`.
* `Set.InjOn.existsUnique_isometry_of_treeSegment`: in a geodesic space, if the points of
  `treeSegment a b` are determined by their distances to `a`, there is a unique isometry
  `[0, d(a, b)] → T` from `a` to `b`.
* `Real.treeSegment_eq_uIcc`: the segments of `ℝ` are the closed intervals.
* `Isometry.preimage_treeSegment`: an isometry pulls back the segment between the images of two
  points to the segment between these points. In particular, the segments of a set of real numbers
  are its closed intervals (`Real.treeSegment_subtype_eq_uIcc`).
* `TauCeti.dist_eq_gromovProduct_of_mem_treeSegment`: in every metric space, a point common to
  `[[x, y]]`, `[[x, z]]` and `[[y, z]]` is at distance `(y | z)_x` from `x`.
* `TauCeti.IsRealTree.range_eq_treeSegment`: the range of the isometry from `a` to `b` is
  `treeSegment a b`.
* `TauCeti.IsRealTree.exists_path_injective_range_eq` and
  `TauCeti.IsRealTree.range_eq_treeSegment_of_injective`: two distinct points are joined by an
  injective path, and every injective path between them has range `treeSegment a b`.
* `TauCeti.IsRealTree.treeSegment_union_eq_of_inter_eq_singleton`: two segments `[[a, c]]` and
  `[[c, b]]` meeting only at `c` have union `[[a, b]]`.
* `TauCeti.IsRealTree.pathConnectedSpace`, `TauCeti.IsRealTree.locallyPathConnectedSpace` and
  `TauCeti.IsRealTree.isGeodesicSpace`. Path connectedness of balls of positive radius follows
  from `TauCeti.IsLengthSpace.isPathConnected_ball`.
* `TauCeti.IsRealTree.infinite`: a real tree with at least two points is infinite.
* `TauCeti.RealTree.isPartialOrder_isAncestor`: the ancestral relation is a partial order in every
  metric space.
* `TauCeti.IsRealTree.existsUnique_treeSegment_inter`: the most recent common ancestor, the unique
  `c` with `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`. It lies on `[[a, b]]`
  (`TauCeti.IsRealTree.mem_treeSegment_of_treeSegment_inter_eq`), and
  `d(a, b) = d(ρ, a) + d(ρ, b) - 2 d(ρ, c)`
  (`TauCeti.IsRealTree.dist_eq_of_treeSegment_inter_eq`).
* `TauCeti.fourPointCondition_iff_gromovProduct`: the four-point condition says
  `(z | w)_x ≥ min ((y | z)_x, (y | w)_x)` for Gromov products.
* `TauCeti.FourPointCondition.of_isometry`: the four-point condition passes to isometrically
  embedded spaces.
* `TauCeti.FourPointCondition.dist_le_max_of_mem_treeSegment`: in a pseudometric space with the
  four-point condition, a point of `treeSegment a b` is at most as far from any point `y` as the
  farther of `a` and `b` is.
* `TauCeti.FourPointCondition.dist_eq_abs_sub_of_mem_treeSegment`: in a pseudometric space with the
  four-point condition, two points `x`, `y` of `treeSegment a b` satisfy
  `d(x, y) = |d(a, x) - d(a, y)|`.
* `TauCeti.FourPointCondition.eq_of_mem_treeSegment`: in a metric space with the four-point
  condition, two points of `treeSegment a b` at the same distance from `a` coincide.
* `TauCeti.FourPointCondition.exists_mem_treeSegment_dist_eq_of_isPreconnected`: in a pseudometric
  space with the four-point condition, a preconnected set containing `a` and `b` contains, for every
  `r ∈ [0, d(a, b)]`, a point of `treeSegment a b` at distance `r` from `a`.
* `TauCeti.FourPointCondition.treeSegment_subset_of_isPreconnected`: in a metric space with the
  four-point condition, a preconnected set containing `a` and `b` contains `treeSegment a b`.
* `TauCeti.IsRealTree.fourPointCondition`: real trees satisfy the four-point condition. Hence a
  preconnected subset of a real tree contains the segments between its points.

## Implementation notes

The proofs work with the arclength parametrization of the segment from `a` to `b`, extended to
`ℝ` by constants. Concatenating the segments from `a` to `x` and from `x` to `b`, for `x` between
`a` and `b`, gives an isometry, which by uniqueness is the segment from `a` to `b`; this identifies
the range of the segment with `treeSegment a b`. The most recent common ancestor is the point of
`[[ρ, a]]` at the largest distance from `ρ` where the parametrizations of `[[ρ, a]]` and `[[ρ, b]]`
still agree. For `a ≠ c` and `c ≠ b`, two segments `[[a, c]]` and `[[c, b]]` meeting only
at `c` concatenate into an injective path from `a` to `b` with range `[[a, b]]`. The union equality
also holds for singleton segments and yields the distance formula.
Rooted at `x`, the Gromov product `(u | v)_x` is the distance from `x` to the most recent common
ancestor of `u` and `v`, which gives the four-point condition.

Let `S` be a preconnected set containing `a` and `b`, and `0 < r < d(a, b)`. In a real tree, let `c`
be the point of `[[a, b]]` at distance `r` from `a`. If `c ∉ S`, then `S` is separated by two open
sets: the points `x` whose projection to `[[a, b]]` is closer to `a` than `c` is, and the other
points, `c` excluded (Le Gall, proof of Theorem 2.2). Both sets can be written with the distances to
`a` and `b` only, without `c`: they are `{x | d(a, x) - d(x, b) < 2 r - d(a, b)}` and
`{x | 2 r - d(a, b) ≤ d(a, x) - d(x, b), r < d(a, x)}`. In a pseudometric space with the
four-point condition the second set is open, whether or not there is a point `c`. So the separation
argument proves that `S` has a point of `treeSegment a b` at distance `r` from `a`. In a metric
space there is at most one such point, so `S` contains `treeSegment a b`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.ContinuumTrees.RealTree`, theorem `mem_image_of_isSegment`: an earlier
  formalization of the separation argument, for segments given as images of paths on `[0, 1]`. Here
  the argument is in
  `TauCeti.FourPointCondition.exists_mem_treeSegment_dist_eq_of_isPreconnected`. It uses the open
  sets of Le Gall's proof, written without the point `c`.
-/

public section

open Set Metric Topology

namespace TauCeti

variable {X T : Type*} [PseudoMetricSpace X] [MetricSpace T]

/-- A **real tree** (Le Gall, Definition 2.1, without the compactness clause): a nonempty metric
space in which any two points `a, b` are joined by a unique isometry `f : [0, d(a, b)] → T` from
`a` to `b`, and in which every injective path from `a` to `b` has the range of that isometry. -/
structure IsRealTree (T : Type*) [MetricSpace T] : Prop where
  /-- A real tree is nonempty. -/
  nonempty : Nonempty T
  /-- Any two points are joined by a unique isometry from `[0, d(a, b)]`. -/
  existsUnique_isometry (a b : T) :
    ∃! f : Icc (0 : ℝ) (dist a b) → T, Isometry f ∧ f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a ∧
      f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b
  /-- Every injective path from `a` to `b` has the range of the isometry from `a` to `b`. -/
  range_eq_of_injective (a b : T) (q : Path a b) (hq : Function.Injective q)
    (f : Icc (0 : ℝ) (dist a b) → T) (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) : range q = range f

/-- A metric space isometric to a real tree is a real tree. -/
theorem IsRealTree.of_isometryEquiv {X : Type*} [MetricSpace X] (hT : IsRealTree T)
    (e : T ≃ᵢ X) : IsRealTree X where
  nonempty := hT.nonempty.map e
  existsUnique_isometry a b := by
    -- the interval `[0, d(a, b)]` is only propositionally that of the preimages of `a` and `b`
    have key (d : ℝ) (h0 : 0 ≤ d) (hd : dist (e.symm a) (e.symm b) = d) :
        ∃! f : Icc (0 : ℝ) d → T, Isometry f ∧ f ⟨0, left_mem_Icc.2 h0⟩ = e.symm a ∧
          f ⟨d, right_mem_Icc.2 h0⟩ = e.symm b := by
      subst hd
      exact hT.existsUnique_isometry _ _
    obtain ⟨f, ⟨hf, hf0, hf1⟩, huniq⟩ := key _ dist_nonneg (e.symm.dist_eq a b)
    refine ⟨e ∘ f, ⟨e.isometry.comp hf, by simp [hf0], by simp [hf1]⟩, fun g ⟨hg, hg0, hg1⟩ => ?_⟩
    rw [← huniq (e.symm ∘ g) ⟨e.symm.isometry.comp hg, by simp [hg0], by simp [hg1]⟩]
    ext s
    simp
  range_eq_of_injective a b q hq f hf hf0 hf1 := by
    have key (d : ℝ) (h0 : 0 ≤ d) (hd : dist (e.symm a) (e.symm b) = d) (g : Icc (0 : ℝ) d → T)
        (hg : Isometry g) (hg0 : g ⟨0, left_mem_Icc.2 h0⟩ = e.symm a)
        (hg1 : g ⟨d, right_mem_Icc.2 h0⟩ = e.symm b) :
        range (q.map e.symm.continuous) = range g := by
      subst hd
      exact hT.range_eq_of_injective _ _ _ (e.symm.injective.comp hq) g hg hg0 hg1
    have h := key _ dist_nonneg (e.symm.dist_eq a b) (e.symm ∘ f) (e.symm.isometry.comp hf)
      (by simp [hf0]) (by simp [hf1])
    rw [Path.map_coe, range_comp, range_comp] at h
    exact e.symm.injective.image_injective h

/-- Being a real tree is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isRealTree_iff {X : Type*} [MetricSpace X] (e : T ≃ᵢ X) :
    IsRealTree T ↔ IsRealTree X :=
  ⟨fun h => h.of_isometryEquiv e, fun h => h.of_isometryEquiv e.symm⟩

/-- The points between `a` and `b`, those `x` with `d(a, x) + d(x, b) = d(a, b)`; in a real tree
this is the segment `[[a, b]]`. -/
def treeSegment (a b : X) : Set X :=
  {x | dist a x + dist x b = dist a b}

/-- Membership in `treeSegment a b`. -/
@[simp]
theorem mem_treeSegment {a b x : X} : x ∈ treeSegment a b ↔ dist a x + dist x b = dist a b :=
  Iff.rfl

/-- The starting point lies in every segment. -/
theorem left_mem_treeSegment (a b : X) : a ∈ treeSegment a b := by
  simp

/-- The end point lies in every segment. -/
theorem right_mem_treeSegment (a b : X) : b ∈ treeSegment a b := by
  simp

/-- Segments are symmetric. -/
theorem treeSegment_comm (a b : X) : treeSegment a b = treeSegment b a := by
  ext x
  simp only [mem_treeSegment, dist_comm, add_comm]

/-- The segment from a point to itself is that point. -/
@[simp]
theorem treeSegment_self (a : T) : treeSegment a a = {a} := by
  ext x
  simp only [mem_treeSegment, dist_self, mem_singleton_iff]
  constructor
  · intro h
    exact dist_eq_zero.1 (by linarith [dist_nonneg (x := a) (y := x), dist_comm a x])
  · rintro rfl
    simp

/-- An isometry pulls back the segment between the images of two points to the segment between these
points. -/
theorem _root_.Isometry.preimage_treeSegment {X : Type*} [MetricSpace X] {f : X → T}
    (hf : Isometry f) (a b : X) : f ⁻¹' treeSegment (f a) (f b) = treeSegment a b := by
  ext x
  simp only [mem_preimage, mem_treeSegment, hf.dist_eq]

/-- The segments of the real line are the closed intervals. -/
@[simp]
theorem _root_.Real.treeSegment_eq_uIcc (a b : ℝ) : treeSegment a b = uIcc a b := by
  ext x
  rw [mem_treeSegment, dist_add_dist_eq_iff, ← mem_segment_iff_wbtw, segment_eq_uIcc]

/-- The segments of a set of real numbers, with the restricted distance and order, are its closed
intervals. -/
@[simp]
theorem _root_.Real.treeSegment_subtype_eq_uIcc {S : Set ℝ} (a b : S) :
    treeSegment a b = uIcc a b := by
  rw [← isometry_subtypeVal.preimage_treeSegment, Real.treeSegment_eq_uIcc]
  exact (OrderEmbedding.subtype (· ∈ S)).preimage_uIcc a b

/-- A point of `[[a, b]]` lies at distance at most `d(a, b)` from `a`. -/
theorem dist_le_of_mem_treeSegment {a b x : X} (hx : x ∈ treeSegment a b) :
    dist a x ≤ dist a b := by
  rw [mem_treeSegment] at hx
  linarith [dist_nonneg (x := x) (y := b)]

/-- An isometry `f : [0, d(a, b)] → X` with `f 0 = a` sends `s` to a point at distance `s` from
`a`. -/
theorem _root_.Isometry.dist_apply_of_apply_zero {a b : X} {f : Icc (0 : ℝ) (dist a b) → X}
    (hf : Isometry f) (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (s : Icc (0 : ℝ) (dist a b)) : dist a (f s) = s := by
  simpa [hf0, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg s.property.1] using
    hf.dist_eq ⟨0, left_mem_Icc.2 dist_nonneg⟩ s

/-- An isometry `f : [0, d(a, b)] → X` from `a` to `b` takes its values in `treeSegment a b`;
this holds in every pseudometric space. -/
theorem _root_.Isometry.range_subset_treeSegment {a b : X} {f : Icc (0 : ℝ) (dist a b) → X}
    (hf : Isometry f) (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) : range f ⊆ treeSegment a b := by
  rintro _ ⟨s, rfl⟩
  have h₂ : dist (f s) b = dist a b - s := by
    simpa [hf1, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 s.property.2)] using
      hf.dist_eq s ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩
  rw [mem_treeSegment, hf.dist_apply_of_apply_zero hf0, h₂]
  ring

/-- In a geodesic space, if the points of `treeSegment a b` are determined by their distances to
`a`, then `a` and `b` are joined by a unique isometry from `[0, d(a, b)]`. -/
theorem _root_.Set.InjOn.existsUnique_isometry_of_treeSegment [IsGeodesicSpace T] {a b : T}
    (h : InjOn (dist a) (treeSegment a b)) :
    ∃! f : Icc (0 : ℝ) (dist a b) → T, Isometry f ∧ f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a ∧
      f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a b
  obtain ⟨g, hf, hf0, hf1, -⟩ := LambdaMetric.isSegment_ofDist_iff.1
    (LambdaMetric.isSegment_ofDist_iff_exists_isGeodesicSegment.2 ⟨γ, hγ, rfl⟩)
  refine ⟨g, ⟨hf, hf0, hf1⟩, fun f ⟨hf', hf0', hf1'⟩ => funext fun s => ?_⟩
  exact h (hf'.range_subset_treeSegment hf0' hf1' (mem_range_self s))
    (hf.range_subset_treeSegment hf0 hf1 (mem_range_self s))
    ((hf'.dist_apply_of_apply_zero hf0' s).trans (hf.dist_apply_of_apply_zero hf0 s).symm)

/-- If `x ∈ [[a, b]]`, then `[[a, x]] ⊆ [[a, b]]`; this holds in every pseudometric space. -/
theorem treeSegment_subset_treeSegment_right {a b x : X} (hx : x ∈ treeSegment a b) :
    treeSegment a x ⊆ treeSegment a b := fun y hy => by
  rw [mem_treeSegment] at hx hy ⊢
  linarith [dist_triangle a y b, dist_triangle y x b]

/-- If `x ∈ [[a, b]]`, then `[[x, b]] ⊆ [[a, b]]`; this holds in every pseudometric space. -/
theorem treeSegment_subset_treeSegment_left {a b x : X} (hx : x ∈ treeSegment a b) :
    treeSegment x b ⊆ treeSegment a b := by
  rw [treeSegment_comm x, treeSegment_comm a]
  rw [treeSegment_comm] at hx
  exact treeSegment_subset_treeSegment_right hx

/-- If `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`, then `[[a, c]]` and `[[c, b]]` meet only at `c`; this
holds in every metric space. -/
theorem treeSegment_inter_treeSegment_eq_singleton {ρ a b c : T}
    (h : treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ c) :
    treeSegment a c ∩ treeSegment c b = {c} := by
  have hc : c ∈ treeSegment ρ a ∩ treeSegment ρ b := h ▸ right_mem_treeSegment ρ c
  refine Subset.antisymm (fun x hx => ?_) (by simp)
  have hxa : x ∈ treeSegment c a := treeSegment_comm a c ▸ hx.1
  -- `x ∈ [[ρ, c]]` and `x ∈ [[c, a]]` with `c ∈ [[ρ, a]]` force `x = c`
  have hρ : x ∈ treeSegment ρ c := h ▸ ⟨treeSegment_subset_treeSegment_left hc.1 hxa,
    treeSegment_subset_treeSegment_left hc.2 hx.2⟩
  have hca := hc.1
  rw [mem_treeSegment] at hρ hxa hca
  rw [mem_singleton_iff, ← dist_le_zero]
  linarith [dist_triangle ρ x a, dist_comm x c]

/-- In every metric space, a point `c` common to the segments `[[x, y]]`, `[[x, z]]` and `[[y, z]]`
is at distance `(y | z)_x` from `x`, where `(y | z)_x` is the Gromov product. -/
theorem dist_eq_gromovProduct_of_mem_treeSegment {x y z c : T} (hxy : c ∈ treeSegment x y)
    (hxz : c ∈ treeSegment x z) (hyz : c ∈ treeSegment y z) :
    dist x c = gromovProduct x y z := by
  rw [mem_treeSegment] at hxy hxz hyz
  rw [gromovProduct_eq]
  linarith [dist_comm y c]

namespace RealTree

/-- `a` is an **ancestor** of `b` in the tree rooted at `ρ`: `a ∈ [[ρ, b]]`. -/
def IsAncestor (ρ a b : T) : Prop :=
  a ∈ treeSegment ρ b

/-- Unfolding `IsAncestor`. -/
theorem isAncestor_iff {ρ a b : T} : IsAncestor ρ a b ↔ a ∈ treeSegment ρ b :=
  Iff.rfl

/-- The root is an ancestor of every point. -/
theorem isAncestor_root (ρ a : T) : IsAncestor ρ ρ a :=
  left_mem_treeSegment ρ a

/-- The ancestor relation based at `ρ` is a partial order in every metric space, with least
element `ρ` (`isAncestor_root`). -/
theorem isPartialOrder_isAncestor (ρ : T) : IsPartialOrder T (IsAncestor ρ) where
  refl a := by
    rw [isAncestor_iff, mem_treeSegment, dist_self, add_zero]
  trans a b c hab hbc := by
    rw [isAncestor_iff, mem_treeSegment] at hab hbc ⊢
    linarith [dist_triangle ρ a c, dist_triangle a b c]
  antisymm a b hab hba := by
    rw [isAncestor_iff, mem_treeSegment] at hab hba
    rw [dist_comm b a] at hba
    exact eq_of_dist_eq_zero (by linarith)

end RealTree

/-- The segment from a fixed point determines its other endpoint in every metric space. -/
theorem treeSegment_injective (ρ : T) : Function.Injective (treeSegment ρ) := by
  intro a b h
  apply (RealTree.isPartialOrder_isAncestor ρ).antisymm
  · apply RealTree.isAncestor_iff.2
    rw [← h]
    exact right_mem_treeSegment ρ a
  · apply RealTree.isAncestor_iff.2
    rw [h]
    exact right_mem_treeSegment ρ b

/-! ### The four-point condition -/

/-- The **four-point condition** (`0`-hyperbolicity): for all `x, y, z, w`,
`d(x, y) + d(z, w) ≤ max (d(x, z) + d(y, w)) (d(x, w) + d(y, z))`. Equivalently, of the three
sums of opposite distances among four points, the largest is attained at least twice. -/
structure FourPointCondition (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- The four-point inequality. -/
  dist_add_dist_le_max (x y z w : X) :
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z)

/-- The four-point condition in terms of Gromov products `(u | v)_x = Metric.gromovProduct x u v`:
`(z | w)_x ≥ min ((y | z)_x, (y | w)_x)` for all `x, y, z, w`. -/
theorem fourPointCondition_iff_gromovProduct :
    FourPointCondition X ↔ ∀ x y z w : X,
      min (gromovProduct x y z) (gromovProduct x y w) ≤ gromovProduct x z w := by
  refine ⟨fun h x y z w => ?_, fun h => ⟨fun x y z w => ?_⟩⟩
  · have := h.dist_add_dist_le_max x y z w
    simp only [gromovProduct_eq, min_le_iff, le_max_iff] at this ⊢
    rcases this with h' | h'
    · right; linarith
    · left; linarith
  · have := h x y z w
    simp only [gromovProduct_eq, min_le_iff, le_max_iff] at this ⊢
    rcases this with h' | h'
    · right; linarith
    · left; linarith

namespace FourPointCondition

/-- The four-point condition passes to a space that embeds isometrically, in particular to every
subspace. -/
theorem of_isometry {Y : Type*} [PseudoMetricSpace Y] (h : FourPointCondition Y) {f : X → Y}
    (hf : Isometry f) : FourPointCondition X where
  dist_add_dist_le_max x y z w := by
    simpa only [hf.dist_eq] using h.dist_add_dist_le_max (f x) (f y) (f z) (f w)

/-- In a pseudometric space with the four-point condition, the distance between two points of
`treeSegment a b` is the absolute value of the difference of their distances to `a`. -/
theorem dist_eq_abs_sub_of_mem_treeSegment (h : FourPointCondition X) {a b x y : X}
    (hx : x ∈ treeSegment a b) (hy : y ∈ treeSegment a b) : dist x y = |dist a x - dist a y| := by
  refine le_antisymm ?_ (by simpa only [dist_comm a] using abs_dist_sub_le x y a)
  have h4 := h.dist_add_dist_le_max x y a b
  rw [mem_treeSegment] at hx hy
  rw [le_abs]
  rcases le_max_iff.1 h4 with h' | h'
  · left; linarith [dist_comm x a]
  · right; linarith [dist_comm y a]

/-- In a metric space with the four-point condition, two points of `treeSegment a b` at the same
distance from `a` coincide. -/
theorem eq_of_mem_treeSegment (h : FourPointCondition T) {a b x y : T}
    (hx : x ∈ treeSegment a b) (hy : y ∈ treeSegment a b) (hxy : dist a x = dist a y) : x = y := by
  rw [← dist_eq_zero, h.dist_eq_abs_sub_of_mem_treeSegment hx hy, hxy, sub_self, abs_zero]

/-- The endpoint distances determine the distance to every point of a segment. -/
theorem dist_eq_max_of_mem_treeSegment (h : FourPointCondition X) {x y m : X}
    (hm : m ∈ treeSegment x y) (z : X) :
    dist z m = max (dist z x - dist x m) (dist z y - dist m y) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [mem_treeSegment] at hm
    have h4 := h.dist_add_dist_le_max z m x y
    rw [dist_comm m x] at h4
    rw [le_max_iff]
    rcases le_max_iff.mp h4 with hx | hy
    · left; linarith
    · right; linarith
  · linarith [dist_triangle z m x, dist_comm m x]
  · linarith [dist_triangle z m y]

/-- Under the four-point condition, a point `x` of `[[a, b]]` is at most as far from any point `y`
as the farther of `a` and `b` is. -/
theorem dist_le_max_of_mem_treeSegment (h : FourPointCondition X) {a b x : X}
    (hx : x ∈ treeSegment a b) (y : X) : dist x y ≤ max (dist a y) (dist b y) := by
  have h4 := h.dist_add_dist_le_max x y a b
  rw [mem_treeSegment] at hx
  grind [dist_comm, dist_nonneg]

/-- **Connected sets have points at all intermediate distances.** In a pseudometric space with the
four-point condition, a preconnected set that contains `a` and `b` contains, for every
`r ∈ [0, d(a, b)]`, a point of `treeSegment a b` at distance `r` from `a`. No completeness is
needed. -/
theorem exists_mem_treeSegment_dist_eq_of_isPreconnected (h : FourPointCondition X)
    {S : Set X} (hS : IsPreconnected S) {a b : X} (ha : a ∈ S) (hb : b ∈ S) {r : ℝ}
    (hr : r ∈ Icc 0 (dist a b)) : ∃ c ∈ S, c ∈ treeSegment a b ∧ dist a c = r := by
  by_contra! hc
  -- if the point `c` at distance `r` from `a` is missing, these two open sets separate `a` from `b`
  have hU : IsOpen {x | dist a x - dist x b < 2 * r - dist a b} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hV : IsOpen {x | 2 * r - dist a b ≤ dist a x - dist x b ∧ r < dist a x} := by
    refine Metric.isOpen_iff.2 fun x ⟨hx, hxr⟩ ↦ ⟨dist a x - r, sub_pos.2 hxr, fun y hy ↦ ?_⟩
    have h4 := h.dist_add_dist_le_max a x b y
    rw [mem_ball, dist_comm] at hy
    refine ⟨not_lt.1 fun hlt ↦ ?_, by linarith [dist_triangle a y x, dist_comm x y]⟩
    rcases le_max_iff.1 h4 with h' | h' <;>
      linarith [dist_triangle a y x, dist_comm x y, dist_comm b y]
  have hr0 : 0 < r := hr.1.lt_of_ne fun h0 ↦
    hc a ha (left_mem_treeSegment a b) (by rw [dist_self, h0])
  have hrb : r < dist a b := hr.2.lt_of_ne fun h1 ↦ hc b hb (right_mem_treeSegment a b) h1.symm
  obtain ⟨x, -, hxU, hxV⟩ := hS _ _ hU hV (fun x hx ↦ or_iff_not_imp_left.2 fun hxU ↦ by
      rw [mem_ofPred_eq, not_lt] at hxU
      refine ⟨hxU, not_le.1 fun hxr ↦ hc x hx (mem_treeSegment.2 ?_) ?_⟩ <;>
        linarith [dist_triangle a x b])
    ⟨a, ha, by simpa using hr0⟩ ⟨b, hb, by rw [dist_self]; linarith, hrb⟩
  exact hxV.1.not_gt hxU

/-- In a metric space with the four-point condition, a preconnected set that contains `a` and `b`
contains `treeSegment a b`. In particular this holds in a real tree
(`TauCeti.IsRealTree.fourPointCondition`). -/
theorem treeSegment_subset_of_isPreconnected (h : FourPointCondition T) {S : Set T}
    (hS : IsPreconnected S) {a b : T} (ha : a ∈ S) (hb : b ∈ S) : treeSegment a b ⊆ S := by
  intro x hx
  obtain ⟨c, hcS, hc, hd⟩ := h.exists_mem_treeSegment_dist_eq_of_isPreconnected hS ha hb
    ⟨dist_nonneg, dist_le_of_mem_treeSegment hx⟩
  exact h.eq_of_mem_treeSegment hc hx hd ▸ hcS

end FourPointCondition

namespace IsRealTree

variable (hT : IsRealTree T)
include hT

/-! ### The parametrized segment -/

/-- The isometry from `[0, d(a, b)]` from `a` to `b`. -/
private noncomputable def iso (a b : T) : Icc (0 : ℝ) (dist a b) → T :=
  (hT.existsUnique_isometry a b).exists.choose

private theorem iso_spec (a b : T) : Isometry (hT.iso a b) ∧
    hT.iso a b ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a ∧
      hT.iso a b ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b :=
  (hT.existsUnique_isometry a b).exists.choose_spec

/-- Every isometry from `[0, d(a, b)]` from `a` to `b` is the chosen one. -/
private theorem eq_iso {a b : T} {f : Icc (0 : ℝ) (dist a b) → T} (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) : f = hT.iso a b :=
  (hT.existsUnique_isometry a b).unique ⟨hf, hf0, hf1⟩ (hT.iso_spec a b)

/-- The segment from `a` to `b` parametrized by arclength, extended to `ℝ` by constants. -/
private noncomputable def geod (a b : T) : ℝ → T :=
  IccExtend dist_nonneg (hT.iso a b)

private theorem geod_eq_iso {a b : T} {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    hT.geod a b s = hT.iso a b ⟨s, hs⟩ :=
  IccExtend_of_mem _ _ hs

private theorem continuous_geod (a b : T) : Continuous (hT.geod a b) :=
  continuous_IccExtend_iff.2 (hT.iso_spec a b).1.continuous

private theorem geod_zero (a b : T) : hT.geod a b 0 = a :=
  (IccExtend_left _ _).trans (hT.iso_spec a b).2.1

private theorem geod_dist (a b : T) : hT.geod a b (dist a b) = b :=
  (IccExtend_right _ _).trans (hT.iso_spec a b).2.2

private theorem dist_geod {a b : T} {s t : ℝ} (hs : s ∈ Icc 0 (dist a b))
    (ht : t ∈ Icc 0 (dist a b)) : dist (hT.geod a b s) (hT.geod a b t) = |s - t| := by
  rw [hT.geod_eq_iso hs, hT.geod_eq_iso ht, (hT.iso_spec a b).1.dist_eq,
    Subtype.dist_eq, Real.dist_eq]

private theorem dist_geod_left {a b : T} {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    dist a (hT.geod a b s) = s := by
  have h := hT.dist_geod (left_mem_Icc.2 dist_nonneg) hs
  rwa [hT.geod_zero, zero_sub, abs_neg, abs_of_nonneg hs.1] at h

private theorem dist_geod_right {a b : T} {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    dist (hT.geod a b s) b = dist a b - s := by
  have h := hT.dist_geod hs (right_mem_Icc.2 dist_nonneg)
  rwa [hT.geod_dist, abs_of_nonpos (by linarith [hs.2]), neg_sub] at h

/-- An isometric parametrization of `[0, d(a, b)]` from `a` to `b` is the chosen one. -/
private theorem eqOn_geod {a b : T} {φ : ℝ → T} (h0 : φ 0 = a) (h1 : φ (dist a b) = b)
    (hφ : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (φ s) (φ t) = |s - t|) :
    EqOn φ (hT.geod a b) (Icc 0 (dist a b)) := by
  have hg : Isometry fun x : Icc (0 : ℝ) (dist a b) => φ x :=
    Isometry.of_dist_eq fun x y => by
      rw [hφ x x.property y y.property, Subtype.dist_eq, Real.dist_eq]
  have := hT.eq_iso hg h0 h1
  intro s hs
  rw [hT.geod_eq_iso hs, ← this]

/-- Concatenating the segments from `a` to `x` and from `x` to `b`, for `x` between `a` and
`b`, gives the segment from `a` to `b`; in particular it passes through `x` at time `d(a, x)`. -/
private theorem geod_dist_of_mem {a b x : T} (hx : x ∈ treeSegment a b) :
    hT.geod a b (dist a x) = x := by
  rw [mem_treeSegment] at hx
  set e := dist a x with he
  have he0 : 0 ≤ e := dist_nonneg
  have hxb : 0 ≤ dist x b := dist_nonneg
  let φ : ℝ → T := fun s => if s ≤ e then hT.geod a x s else hT.geod x b (s - e)
  have h1 : ∀ s ≤ e, φ s = hT.geod a x s := fun s hs => by simp [φ, hs]
  have h2 : ∀ s, e ≤ s → φ s = hT.geod x b (s - e) := fun s hs => by
    rcases hs.lt_or_eq with h | h
    · simp [φ, not_le.2 h]
    · rw [← h, sub_self, hT.geod_zero, h1 e le_rfl, he, hT.geod_dist]
  have hle : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), s ≤ t →
      dist (φ s) (φ t) ≤ t - s := by
    intro s hs t ht hst
    rcases le_total t e with hte | hte
    · rw [h1 s (hst.trans hte), h1 t hte, hT.dist_geod ⟨hs.1, hst.trans hte⟩ ⟨ht.1, hte⟩,
        abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    rcases le_total e s with hes | hse
    · rw [h2 s hes, h2 t hte, hT.dist_geod ⟨by linarith, by linarith [hs.2]⟩
        ⟨by linarith, by linarith [ht.2]⟩, sub_sub_sub_cancel_right,
        abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    rw [h1 s hse, h2 t hte]
    refine (dist_triangle _ x _).trans ?_
    rw [hT.dist_geod_right ⟨hs.1, hse⟩, hT.dist_geod_left ⟨by linarith, by linarith [ht.2]⟩]
    linarith
  have h0 : φ 0 = a := by rw [h1 0 he0, hT.geod_zero]
  have hb : φ (dist a b) = b := by
    rw [h2 _ (by linarith), show dist a b - e = dist x b by linarith, hT.geod_dist]
  have hψ : IsGeodesicSegment (fun t => φ (t * dist a b)) a b := by
    refine isGeodesicSegment_of_dist_le (by rw [zero_mul, h0]) (by rw [one_mul, hb]) ?_
    intro s hs t ht hst
    rw [sub_mul]
    exact hle _ (unitInterval.coe_mul_mem_Icc ⟨s, hs⟩ dist_nonneg)
      _ (unitInterval.coe_mul_mem_Icc ⟨t, ht⟩ dist_nonneg)
      (mul_le_mul_of_nonneg_right hst dist_nonneg)
  have hφ : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (φ s) (φ t) = |s - t| := by
    intro s hs t ht
    by_cases hd : dist a b = 0
    · have hst : s = t := by grind
      simp [hst]
    simpa only [div_mul_cancel₀ _ hd] using hψ.dist_apply_div hs ht
  have := hT.eqOn_geod h0 hb hφ ⟨he0, by linarith⟩
  rw [← this, h1 e le_rfl, hT.geod_dist]

/-- **The segment of a real tree is the range of the isometry.** In a real tree, the range of
an isometry `f : [0, d(a, b)] → T` from `a` to `b` is `treeSegment a b`. -/
theorem range_eq_treeSegment {a b : T} {f : Icc (0 : ℝ) (dist a b) → T} (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) :
    range f = treeSegment a b := by
  refine Subset.antisymm (hf.range_subset_treeSegment hf0 hf1) fun x hx => ?_
  rw [hT.eq_iso hf hf0 hf1]
  have hmem : dist a x ∈ Icc 0 (dist a b) := ⟨dist_nonneg, dist_le_of_mem_treeSegment hx⟩
  exact ⟨⟨dist a x, hmem⟩, by rw [← hT.geod_eq_iso hmem, hT.geod_dist_of_mem hx]⟩

private theorem range_iso (a b : T) : range (hT.iso a b) = treeSegment a b :=
  hT.range_eq_treeSegment (hT.iso_spec a b).1 (hT.iso_spec a b).2.1 (hT.iso_spec a b).2.2

private theorem geod_mem_treeSegment {a b : T} {s : ℝ} (hs : s ∈ Icc 0 (dist a b)) :
    hT.geod a b s ∈ treeSegment a b := by
  rw [← hT.range_iso a b, hT.geod_eq_iso hs]
  exact mem_range_self _

/-- Two points `c, w` of `[[a, x]]` with `d(a, c) ≤ d(a, w)` satisfy `c ∈ [[a, w]]`: the segment
is ordered by the distance from `a`. -/
theorem mem_treeSegment_of_dist_le {a x c w : T} (hc : c ∈ treeSegment a x)
    (hw : w ∈ treeSegment a x) (h : dist a c ≤ dist a w) : c ∈ treeSegment a w := by
  have hc' := hT.geod_dist_of_mem hc
  have hw' := hT.geod_dist_of_mem hw
  rw [mem_treeSegment]
  have hcw : dist c w = dist a w - dist a c := by
    rw [← hc', ← hw', hT.dist_geod ⟨dist_nonneg, dist_le_of_mem_treeSegment hc⟩
      ⟨dist_nonneg, dist_le_of_mem_treeSegment hw⟩, abs_of_nonpos (by linarith), hc', hw']
    ring
  rw [hcw]
  ring

/-! ### Injective paths -/

/-- In a real tree, two distinct points are joined by an injective path whose range is
`treeSegment a b`. -/
theorem exists_path_injective_range_eq {a b : T} (hab : a ≠ b) :
    ∃ q : Path a b, Function.Injective q ∧ range q = treeSegment a b := by
  obtain ⟨hf, hf0, hf1⟩ := hT.iso_spec a b
  exact ⟨hf.toPath hf0 hf1, (hf.injective_toPath_iff hf0 hf1).2 hab,
    (hf.range_toPath hf0 hf1).trans (hT.range_iso a b)⟩

/-- In a real tree, every injective path from `a` to `b` has range `treeSegment a b`. -/
theorem range_eq_treeSegment_of_injective {a b : T} (q : Path a b)
    (hq : Function.Injective q) : range q = treeSegment a b := by
  rw [hT.range_eq_of_injective a b q hq _ (hT.iso_spec a b).1 (hT.iso_spec a b).2.1
    (hT.iso_spec a b).2.2]
  exact hT.range_iso a b

/-- **Two segments meeting at one point.** In a real tree, if `[[a, c]]` and `[[c, b]]` meet
only at `c`, then their union is `[[a, b]]`, even if one of the segments is a singleton. -/
theorem treeSegment_union_eq_of_inter_eq_singleton {a b c : T}
    (h : treeSegment a c ∩ treeSegment c b = {c}) :
    treeSegment a c ∪ treeSegment c b = treeSegment a b := by
  rcases eq_or_ne a c with rfl | hac
  · rw [treeSegment_self, singleton_union, insert_eq_of_mem (left_mem_treeSegment _ _)]
  rcases eq_or_ne c b with rfl | hcb
  · rw [treeSegment_self, union_singleton, insert_eq_of_mem (right_mem_treeSegment _ _)]
  obtain ⟨p₁, hp₁, hr₁⟩ := hT.exists_path_injective_range_eq hac
  obtain ⟨p₂, hp₂, hr₂⟩ := hT.exists_path_injective_range_eq hcb
  have hinj := Path.injective_trans hp₁ hp₂ (by rw [hr₁, hr₂]; exact h)
  rw [← hr₁, ← hr₂, ← Path.trans_range, hT.range_eq_treeSegment_of_injective _ hinj]

/-- A real tree is a geodesic space. -/
theorem isGeodesicSpace : IsGeodesicSpace T where
  exists_isGeodesicSegment a b := by
    refine ⟨fun s => hT.geod a b (s * dist a b), ⟨?_, ?_, fun s hs t ht => ?_⟩⟩
    · rw [zero_mul, hT.geod_zero]
    · rw [one_mul, hT.geod_dist]
    · rw [hT.dist_geod (unitInterval.coe_mul_mem_Icc ⟨s, hs⟩ dist_nonneg)
        (unitInterval.coe_mul_mem_Icc ⟨t, ht⟩ dist_nonneg),
        ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]

/-- A real tree is path connected. -/
theorem pathConnectedSpace : PathConnectedSpace T := by
  have := hT.isGeodesicSpace
  have := hT.nonempty
  exact IsLengthSpace.pathConnectedSpace

/-- A real tree with at least two points is infinite. -/
protected theorem infinite [Nontrivial T] : Infinite T :=
  have := hT.pathConnectedSpace
  PreconnectedSpace.infinite

/-- A real tree is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace T := by
  have := hT.isGeodesicSpace
  exact IsLengthSpace.locallyPathConnectedSpace

/-! ### Most recent common ancestors -/

/-- **Most recent common ancestors.** In a real tree, for all `ρ, a, b` there is a unique `c`
with `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`. -/
theorem existsUnique_treeSegment_inter (ρ a b : T) :
    ∃! c : T, treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ c := by
  set M := min (dist ρ a) (dist ρ b)
  set A := {s ∈ Icc 0 M | hT.geod ρ a s = hT.geod ρ b s}
  have hAc : IsClosed A :=
    isClosed_Icc.inter (isClosed_eq (hT.continuous_geod ρ a) (hT.continuous_geod ρ b))
  have hA0 : (0 : ℝ) ∈ A :=
    ⟨left_mem_Icc.2 (le_min dist_nonneg dist_nonneg), by rw [hT.geod_zero, hT.geod_zero]⟩
  have hAb : BddAbove A := ⟨M, fun s hs => hs.1.2⟩
  have hm : sSup A ∈ A := hAc.csSup_mem ⟨0, hA0⟩ hAb
  have hma : sSup A ∈ Icc 0 (dist ρ a) := ⟨hm.1.1, hm.1.2.trans (min_le_left _ _)⟩
  have hmb : sSup A ∈ Icc 0 (dist ρ b) := ⟨hm.1.1, hm.1.2.trans (min_le_right _ _)⟩
  have hca : hT.geod ρ a (sSup A) ∈ treeSegment ρ a := hT.geod_mem_treeSegment hma
  have hcb : hT.geod ρ a (sSup A) ∈ treeSegment ρ b := by
    rw [hm.2]
    exact hT.geod_mem_treeSegment hmb
  have heq : treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ (hT.geod ρ a (sSup A)) := by
    refine Subset.antisymm (fun x hx => hT.mem_treeSegment_of_dist_le hx.1 hca ?_)
      fun x hx => ⟨treeSegment_subset_treeSegment_right hca hx,
        treeSegment_subset_treeSegment_right hcb hx⟩
    -- `d(ρ, x)` lies in `A`, so it is at most `sup A = d(ρ, c)`
    rw [hT.dist_geod_left hma]
    refine le_csSup hAb ⟨⟨dist_nonneg, le_min (dist_le_of_mem_treeSegment hx.1)
      (dist_le_of_mem_treeSegment hx.2)⟩, ?_⟩
    rw [hT.geod_dist_of_mem hx.1, hT.geod_dist_of_mem hx.2]
  exact ⟨_, heq, fun _ hc' => treeSegment_injective ρ (hc'.symm.trans heq)⟩

/-- In a real tree, if `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`, then `c` lies on `[[a, b]]`. -/
theorem mem_treeSegment_of_treeSegment_inter_eq {ρ a b c : T}
    (h : treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ c) : c ∈ treeSegment a b := by
  -- `[[a, c]]` and `[[c, b]]` meet only at `c`, so their union is `[[a, b]]`
  rw [← hT.treeSegment_union_eq_of_inter_eq_singleton
    (treeSegment_inter_treeSegment_eq_singleton h)]
  exact Or.inl (right_mem_treeSegment a c)

/-- **The distance formula.** In a real tree, if `[[ρ, a]] ∩ [[ρ, b]] = [[ρ, c]]`, then
`d(a, b) = d(ρ, a) + d(ρ, b) - 2 d(ρ, c)`. -/
theorem dist_eq_of_treeSegment_inter_eq {ρ a b c : T}
    (h : treeSegment ρ a ∩ treeSegment ρ b = treeSegment ρ c) :
    dist a b = dist ρ a + dist ρ b - 2 * dist ρ c := by
  have hc : c ∈ treeSegment ρ a ∩ treeSegment ρ b := h ▸ right_mem_treeSegment ρ c
  have hd := dist_eq_gromovProduct_of_mem_treeSegment hc.1 hc.2
    (hT.mem_treeSegment_of_treeSegment_inter_eq h)
  rw [gromovProduct_eq] at hd
  linarith only [hd]

/-- **Real trees satisfy the four-point condition.** -/
theorem fourPointCondition : FourPointCondition T where
  dist_add_dist_le_max x y z w := by
    -- Rooted at `x`, the Gromov product `(u | v)_x` is the distance from `x` to the most recent
    -- common ancestor of `u` and `v`. The ancestors `c₁` of `y, z` and `c₂` of `y, w` both lie
    -- on `[[x, y]]`, and the one closer to `x` is an ancestor of `z` and of `w`.
    obtain ⟨c₁, h₁, -⟩ := hT.existsUnique_treeSegment_inter x y z
    obtain ⟨c₂, h₂, -⟩ := hT.existsUnique_treeSegment_inter x y w
    obtain ⟨c₃, h₃, -⟩ := hT.existsUnique_treeSegment_inter x z w
    have m₁ : c₁ ∈ treeSegment x y ∩ treeSegment x z := h₁ ▸ right_mem_treeSegment x c₁
    have m₂ : c₂ ∈ treeSegment x y ∩ treeSegment x w := h₂ ▸ right_mem_treeSegment x c₂
    have d₁ := hT.dist_eq_of_treeSegment_inter_eq h₁
    have d₂ := hT.dist_eq_of_treeSegment_inter_eq h₂
    have d₃ := hT.dist_eq_of_treeSegment_inter_eq h₃
    rcases le_total (dist x c₂) (dist x c₁) with h | h
    · -- `c₂ ∈ [[x, c₁]] ⊆ [[x, z]]` and `c₂ ∈ [[x, w]]`, so `c₂ ∈ [[x, c₃]]`
      have hc : c₂ ∈ treeSegment x c₃ := h₃ ▸ ⟨treeSegment_subset_treeSegment_right m₁.2
        (hT.mem_treeSegment_of_dist_le m₂.1 m₁.1 h), m₂.2⟩
      have := dist_le_of_mem_treeSegment hc
      exact le_max_of_le_left (by linarith)
    · -- `c₁ ∈ [[x, c₂]] ⊆ [[x, w]]` and `c₁ ∈ [[x, z]]`, so `c₁ ∈ [[x, c₃]]`
      have hc : c₁ ∈ treeSegment x c₃ := h₃ ▸ ⟨m₁.2, treeSegment_subset_treeSegment_right m₂.2
        (hT.mem_treeSegment_of_dist_le m₁.1 m₂.1 h)⟩
      have := dist_le_of_mem_treeSegment hc
      exact le_max_of_le_right (by linarith)

end IsRealTree

end TauCeti
