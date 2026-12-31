/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Contour
public import TauCeti.Combinatorics.Tree.Plane.ScaledTree
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Topology.MetricSpace.RealTree.CodedTree
import TauCeti.Topology.UnitInterval

/-!
# Plane trees in the real trees coded by their contour functions

Let `t` be a plane tree with `n` vertices and contour function `C`, and let `a ≥ 0`. The real tree
`T_{a C}` coded by `a C` is made of segments of length `a`, one for each edge of `t`, glued along
the genealogy of `t`. For the vertices, this says the following. The map that sends a vertex `u` to
`p_{a C}(b_u / (2(n - 1)))`, with `b_u` the step at which the depth-first walk first visits `u`, is
an isometry from the plane tree with edges of length `a` into `T_{a C}` (for `n = 1` the time is
read as `0`, and the only vertex is sent to the root). The map sends the root to the root.

For the edges, it says that `T_{a C}` is the union of the segments between the images of the
vertices and those of their parents, and that two of these segments meet only at their common ends.
Here the root is its own parent, and its segment is a point; the other segments have length `a`.

Every point of `T_{a C}` is at distance at most `a` from the image of a vertex. Hence the two spaces
are at Gromov–Hausdorff distance at most `a`.

This compares large plane trees, with small edge lengths, with trees coded by continuous functions,
which depend continuously on the function.

## Main definitions

* `TauCeti.ScaledTree.toCodedTree t ha`: the map from `ScaledTree t a` to `T_{a C}`.

## Main statements

* `TauCeti.ScaledTree.toCodedTree_vertex_contourAddresses`: the vertex visited at the step `k` is
  sent to `p_{a C}(k / (2(n - 1)))`, whether or not this is its first visit.
* `TauCeti.ScaledTree.toCodedTree_vertex_getElem`: the `i`-th vertex in depth-first order is sent to
  `p_{a C}((2 i - H_i) / (2(n - 1)))`, with `H` the height function; for `n = 1` the time is `0`.
* `TauCeti.ScaledTree.isometry_toCodedTree`: the map is an isometry.
* `TauCeti.CodedTree.proj_mem_treeSegment_contourTime`: during a step of the walk, the coded point
  is on the segment between the points coded by the start and by the end of the step.
* `TauCeti.ScaledTree.iUnion_treeSegment_toCodedTree_parent`: `T_{a C}` is the union of the segments
  between the images of the vertices and those of their parents.
* `Isometry.treeSegment_parent_inter_treeSegment_parent`: for every isometry from the plane tree
  with edges of length `|a|` to a metric space, the segments between two different vertices and
  their parents meet only at their common ends.
* `TauCeti.ScaledTree.exists_dist_toCodedTree_vertex_le`: every point of `T_{a C}` is at distance at
  most `a` from the image of a vertex. By `TauCeti.ScaledTree.dist_proj_toCodedTree_vertex_le`, for
  a time in a given step of the walk this vertex can be either end of the step.
* `TauCeti.ScaledTree.hausdorffEDist_range_toCodedTree_le`: the image of the vertices is at
  Hausdorff distance at most `a` from the whole tree.
* `TauCeti.ghDist_scaledTree_codedTree_le`: the Gromov–Hausdorff distance is at most `a`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §2.2, p. 277.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, proof of Theorem 3.9 and (8), p. 21.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  modules `BGW.ContinuumTrees.ContourEmbedding`, theorem `isometry_vertexEmbedding`, and
  `BGW.ContinuumTrees.ContourDensity`, theorem `exists_vertex_dist_le_one`: an earlier
  formalization of the isometry and of the covering by balls around the vertices, for edges of
  length `1`. Here the edge length is any `a ≥ 0`, and both follow from the distance between any two
  steps of the walk. The module `BGW.ContinuumTrees.WeightedEdgeSubdivision` (theorems
  `eq_root_or_mem_incomingEdge_isometry` and `dist_incomingEdge`) has an earlier formalization of
  the covering by the edges and of their lengths, for positive lengths that depend on the edge.
-/

public noncomputable section

open Set unitInterval

namespace TauCeti

variable {α : Type*} {t : PlaneTree α} {a : ℝ}

/-- Two steps at which the walk around `t` visits `u` and `v` give points of `T_{a C}` at distance
`a` times the number of edges between `u` and `v`. -/
theorem CodedTree.dist_proj_contourTime (ha : 0 ≤ a) (j k : ℕ) :
    dist (proj (a • t.contourFunction) (t.contourTime j))
        (proj (a • t.contourFunction) (t.contourTime k)) =
      a * (t.contourAddresses.getD j []).addressDist (t.contourAddresses.getD k []) := by
  rw [dist_proj, codingDist_smul ha, PlaneTree.codingDist_contourFunction]

/-- During the step `k` of the walk around `t`, the coded point of `T_{a C}` is on the segment
between the points coded by the start and by the end of the step. For the last grid time,
`k = 2(n - 1)`, these two points are the same; for `a ≥ 0` they are the root. -/
theorem CodedTree.proj_mem_treeSegment_contourTime (a : ℝ) {s : I} {k : ℕ}
    (hs : ((2 * (t.size - 1) : ℕ) : ℝ) * s ∈ Icc (k : ℝ) (k + 1)) :
    proj (a • t.contourFunction) s ∈
      treeSegment (proj (a • t.contourFunction) (t.contourTime k))
        (proj (a • t.contourFunction) (t.contourTime (k + 1))) := by
  have hle := mul_le_of_le_one_right (Nat.cast_nonneg (2 * (t.size - 1))) s.property.2
  have h₀ := t.mul_contourTime_eq_min k
  have h₁ := t.mul_contourTime_eq_min (k + 1)
  rw [Nat.cast_min, min_eq_left (hs.1.trans hle)] at h₀
  rw [Nat.cast_min, Nat.cast_add_one] at h₁
  rw [PlaneTree.contourFunction_eq_interpolate, ← interpolate_const_mul]
  apply proj_interpolate_mem_treeSegment (k := k)
  · rw [h₀]
    exact left_mem_Icc.2 (by simp)
  · rw [h₁]
    exact ⟨le_min (by simp) (hs.1.trans hle), min_le_left _ _⟩
  · rw [h₀, h₁]
    exact Icc_subset_uIcc ⟨hs.1, le_min hs.2 hle⟩

namespace ScaledTree

private theorem dist_proj_contourTime_idxOf (ha : 0 ≤ a) (u v : TreeVertex t) :
    dist (CodedTree.proj (a • t.contourFunction) (t.contourTime (t.contourAddresses.idxOf u.val)))
        (CodedTree.proj (a • t.contourFunction) (t.contourTime (t.contourAddresses.idxOf v.val))) =
      dist (vertex t a u) (vertex t a v) := by
  rw [CodedTree.dist_proj_contourTime ha, PlaneTree.contourAddresses_getD_idxOf u.property,
    PlaneTree.contourAddresses_getD_idxOf v.property, dist_vertex, abs_of_nonneg ha]

/-- The map from the plane tree `t` with edges of length `a ≥ 0` to the tree coded by `a C`, with
`C` the contour function of `t`: a vertex is sent to the point coded by the time of its first
visit. -/
def toCodedTree (t : PlaneTree α) (ha : 0 ≤ a) :
    ScaledTree t a → CodedTree (a • t.contourFunction) :=
  lift t a (fun u ↦ CodedTree.proj _ (t.contourTime (t.contourAddresses.idxOf u.val)))
    fun u v h ↦ by
      rw [← dist_eq_zero, dist_proj_contourTime_idxOf ha, h, dist_self]

/-- A vertex is sent to the point coded by the time of its first visit. -/
@[simp]
theorem toCodedTree_vertex (ha : 0 ≤ a) (u : TreeVertex t) :
    toCodedTree t ha (vertex t a u) =
      CodedTree.proj _ (t.contourTime (t.contourAddresses.idxOf u.val)) :=
  lift_vertex _ _ _ _ _

/-- The plane tree with edges of length `a` is isometrically embedded in the tree coded by `a`
times its contour function. -/
theorem isometry_toCodedTree (t : PlaneTree α) (ha : 0 ≤ a) : Isometry (toCodedTree t ha) :=
  Isometry.of_dist_eq <| (surjective_vertex t a).forall₂.2 fun u v ↦ by
    rw [toCodedTree_vertex, toCodedTree_vertex, dist_proj_contourTime_idxOf ha]

/-- The vertex visited at the step `k` is sent to the point coded by the time of this step. -/
theorem toCodedTree_vertex_contourAddresses (ha : 0 ≤ a) (k : ℕ) :
    toCodedTree t ha (vertex t a ⟨_, t.contourAddresses_getD_mem_vertices k⟩) =
      CodedTree.proj _ (t.contourTime k) := by
  have hu := t.contourAddresses_getD_mem_vertices k
  rw [toCodedTree_vertex, ← dist_eq_zero, CodedTree.dist_proj_contourTime ha,
    PlaneTree.contourAddresses_getD_idxOf hu]
  simp

/-- If the walk is at the vertex `u` at the step `k`, then `u` is sent to the point coded by the
time of this step. -/
theorem toCodedTree_vertex_of_contourAddr_eq (ha : 0 ≤ a) {k : ℕ} {u : TreeVertex t}
    (hu : t.contourAddr k = u) :
    toCodedTree t ha (vertex t a u) = CodedTree.proj _ (t.contourTime k) := by
  rw [PlaneTree.contourAddr_def] at hu
  obtain rfl : ⟨_, t.contourAddresses_getD_mem_vertices k⟩ = u := Subtype.ext hu
  exact toCodedTree_vertex_contourAddresses ha k

/-- The `i`-th vertex in depth-first order is sent to the point coded by the time of the step
`2 i - H_i`, with `H` the height function. -/
theorem toCodedTree_vertex_getElem (ha : 0 ≤ a) {i : ℕ} (hi : i < t.vertices.length) :
    toCodedTree t ha (vertex t a ⟨t.vertices[i], List.getElem_mem hi⟩) =
      CodedTree.proj _ (t.contourTime (2 * i - t.heights.getD i 0)) := by
  rw [toCodedTree_vertex, ← PlaneTree.idxOf_contourAddresses_getD_vertices t
    (by rwa [← t.length_vertices]), List.getD_eq_getElem _ _ hi]

/-- The root is sent to the root. -/
@[simp]
theorem toCodedTree_root (t : PlaneTree α) (ha : 0 ≤ a) :
    toCodedTree t ha (root t a) = CodedTree.root _ := by
  rw [root_def, toCodedTree_vertex, CodedTree.root_def]
  cases t
  simp

/-- Every point of the tree coded by `a` times the contour function is at distance at most `a` from
the image of a vertex. -/
theorem exists_dist_toCodedTree_vertex_le (ha : 0 ≤ a) (x : CodedTree (a • t.contourFunction)) :
    ∃ u, dist x (toCodedTree t ha (vertex t a u)) ≤ a := by
  obtain ⟨s, rfl⟩ := CodedTree.surjective_proj _ x
  obtain ⟨k, -, hsk⟩ := t.exists_codingDist_contourFunction_le_one s
  refine ⟨⟨_, t.contourAddresses_getD_mem_vertices k⟩, ?_⟩
  rw [toCodedTree_vertex_contourAddresses ha, CodedTree.dist_proj, codingDist_smul ha]
  exact mul_le_of_le_one_right ha hsk

/-- For `a ≥ 0`, a point of the tree coded by `a` times the contour function, given by a time in the
step `k` of the walk, is on the edge above a vertex `u`, where `u` and its parent are the two ends
of this step. (For the last grid time, both ends are the root.) -/
private theorem exists_proj_mem_treeSegment_toCodedTree_parent (ha : 0 ≤ a) {s : I} {k : ℕ}
    (hs : ((2 * (t.size - 1) : ℕ) : ℝ) * s ∈ Icc (k : ℝ) (k + 1)) :
    ∃ u : TreeVertex t, s(t.contourAddr k, t.contourAddr (k + 1)) = s(u.val, (t.parent u).val) ∧
      CodedTree.proj (a • t.contourFunction) s ∈
        treeSegment (toCodedTree t ha (vertex t a (t.parent u)))
          (toCodedTree t ha (vertex t a u)) := by
  obtain ⟨u, hu, h⟩ := t.exists_sym2_contourAddr_eq k
  have hs := CodedTree.proj_mem_treeSegment_contourTime a hs
  rw [← t.val_parent ⟨u, hu⟩] at h
  refine ⟨⟨u, hu⟩, h, ?_⟩
  rcases Sym2.eq_iff.1 h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rwa [toCodedTree_vertex_of_contourAddr_eq ha h₁, toCodedTree_vertex_of_contourAddr_eq ha h₀,
      treeSegment_comm]
  · rwa [toCodedTree_vertex_of_contourAddr_eq ha h₀, toCodedTree_vertex_of_contourAddr_eq ha h₁]

/-- For `a ≥ 0`, a point of the tree coded by `a` times the contour function, given by a time in the
step `k` of the walk, is at distance at most `a` from the image of a vertex at which this step
starts or ends. -/
theorem dist_proj_toCodedTree_vertex_le (ha : 0 ≤ a) {s : I} {k : ℕ}
    (hs : ((2 * (t.size - 1) : ℕ) : ℝ) * s ∈ Icc (k : ℝ) (k + 1)) {u : TreeVertex t}
    (hu : t.contourAddr k = u ∨ t.contourAddr (k + 1) = u) :
    dist (CodedTree.proj (a • t.contourFunction) s) (toCodedTree t ha (vertex t a u)) ≤ a := by
  obtain ⟨w, hw, hs⟩ := exists_proj_mem_treeSegment_toCodedTree_parent ha hs
  have hle := (dist_parent_vertex_le a w).trans_eq (abs_of_nonneg ha)
  rw [← (isometry_toCodedTree t ha).dist_eq] at hle
  have huw : u.val ∈ s(w.val, (t.parent w).val) := hw ▸ Sym2.mem_iff.2 (hu.imp Eq.symm Eq.symm)
  rw [dist_comm]
  rcases Sym2.mem_iff.1 huw with h | h <;> obtain rfl := Subtype.ext h
  · rw [treeSegment_comm] at hs
    rw [dist_comm] at hle
    exact (dist_le_of_mem_treeSegment hs).trans hle
  · exact (dist_le_of_mem_treeSegment hs).trans hle

/-- For `a ≥ 0`, the image of the vertices is at Hausdorff distance at most `a` from the whole tree
coded by `a` times the contour function. -/
theorem hausdorffEDist_range_toCodedTree_le (t : PlaneTree α) (ha : 0 ≤ a) :
    Metric.hausdorffEDist (range (toCodedTree t ha)) univ ≤ ENNReal.ofReal a := by
  refine Metric.hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, mem_univ _, by simp⟩) fun x _ ↦ ?_
  obtain ⟨u, hu⟩ := exists_dist_toCodedTree_vertex_le ha x
  exact ⟨_, mem_range_self _, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hu⟩

/-- **The tree coded by the contour function of a plane tree is the union of its edges.** For
`a ≥ 0`, the tree coded by `a` times the contour function of `t` is the union of the segments that
join the image of each vertex of `t` to the image of its parent. These segments have length `a`
(`TauCeti.ScaledTree.dist_parent_vertex`), except the one of the root, its own parent, which is a
point. -/
theorem iUnion_treeSegment_toCodedTree_parent (t : PlaneTree α) (ha : 0 ≤ a) :
    ⋃ u, treeSegment (toCodedTree t ha (vertex t a (t.parent u)))
      (toCodedTree t ha (vertex t a u)) = univ := by
  refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
  obtain ⟨s, rfl⟩ := CodedTree.surjective_proj _ x
  obtain ⟨u, -, hu⟩ := exists_proj_mem_treeSegment_toCodedTree_parent ha
    (Ico_subset_Icc_self (natCast_mul_mem_Ico_floor (2 * (t.size - 1)) s))
  exact ⟨u, hu⟩

/-- The parent of a vertex is on the segment from the root to this vertex. -/
theorem vertex_parent_mem_treeSegment (a : ℝ) (u : TreeVertex t) :
    vertex t a (t.parent u) ∈ treeSegment (root t a) (vertex t a u) := by
  rcases eq_or_ne u default with rfl | hu
  · simp
  have hu' : 0 < u.val.length := List.length_pos_iff.2 (TreeVertex.val_eq_nil_iff.not.2 hu)
  rw [mem_treeSegment, dist_parent_vertex a hu]
  simp [Nat.cast_pred hu', mul_sub]

end ScaledTree

/-- Let the vertices of `t`, with edges of length `|a|`, be embedded isometrically in a metric
space, and let `u` and `v` be two different vertices. A point which is both between `u` and its
parent and between `v` and its parent is `u` or its parent. -/
private theorem _root_.Isometry.eq_or_eq_of_mem_treeSegment_parent {X : Type*} [MetricSpace X]
    {f : ScaledTree t a → X} (hf : Isometry f) {u v : TreeVertex t} (huv : u ≠ v)
    {x : X} (hu : x ∈ treeSegment (f (.vertex t a (t.parent u))) (f (.vertex t a u)))
    (hv : x ∈ treeSegment (f (.vertex t a (t.parent v))) (f (.vertex t a v))) :
    x = f (.vertex t a (t.parent u)) ∨ x = f (.vertex t a u) := by
  -- A point of the edge above `w` is on the segment from the root to `w`.
  have hroot {w : TreeVertex t}
      (hx : x ∈ treeSegment (f (.vertex t a (t.parent w))) (f (.vertex t a w))) :
      dist (f (.root t a)) x + dist x (f (.vertex t a w)) = |a| * w.val.length := by
    have hw : f (.vertex t a (t.parent w)) ∈ treeSegment (f (.root t a)) (f (.vertex t a w)) := by
      simpa only [mem_treeSegment, hf.dist_eq] using ScaledTree.vertex_parent_mem_treeSegment a w
    rw [← ScaledTree.dist_root_vertex, ← hf.dist_eq]
    exact mem_treeSegment.1 (treeSegment_subset_treeSegment_left hw hx)
  have hle (w : TreeVertex t) : dist (f (.vertex t a (t.parent w))) (f (.vertex t a w)) ≤ |a| :=
    (hf.dist_eq _ _).trans_le (ScaledTree.dist_parent_vertex_le a w)
  by_contra! hx
  have hu₀ := dist_pos.2 hx.1
  have hu₁ := dist_pos.2 hx.2
  have hu₂ := hroot hu
  have hv₂ := hroot hv
  have hv₀ := dist_nonneg (x := x) (y := f (.vertex t a (t.parent v)))
  have hv₁ := dist_nonneg (x := x) (y := f (.vertex t a v))
  rw [mem_treeSegment, dist_comm _ x] at hu hv
  have ha : 0 < |a| := by linarith [hle u]
  -- Since `x` is strictly between the ends of the first edge, `u` and `v` have the same depth.
  have h₁ : (u.val.length : ℝ) < v.val.length + 1 :=
    lt_of_mul_lt_mul_left (by linarith [hle u]) ha.le
  have h₂ : (v.val.length : ℝ) < u.val.length + 1 :=
    lt_of_mul_lt_mul_left (by linarith [hle v]) ha.le
  have hlen : u.val.length = v.val.length :=
    le_antisymm (Nat.lt_add_one_iff.1 (by exact_mod_cast h₁))
      (Nat.lt_add_one_iff.1 (by exact_mod_cast h₂))
  -- They are at distance less than two edges, so they are equal.
  have h₃ := dist_triangle_left (f (.vertex t a u)) (f (.vertex t a v)) x
  rw [hf.dist_eq, ScaledTree.dist_vertex] at h₃
  rw [hlen] at hu₂
  have h₄ : (u.val.addressDist v.val : ℝ) < 2 :=
    lt_of_mul_lt_mul_left (by linarith [hle u]) ha.le
  exact huv (Subtype.ext (List.eq_of_length_eq_of_addressDist_lt_two hlen (by exact_mod_cast h₄)))

/-- **Two edges of a plane tree meet only at their common ends.** Let the vertices of `t`, with
edges of length `|a|`, be embedded isometrically in a metric space, for instance in the tree coded
by `a` times the contour function when `a ≥ 0` (`TauCeti.ScaledTree.isometry_toCodedTree`). For two
different vertices `u` and `v`, a point is both between the images of `u` and its parent and between
the images of `v` and its parent exactly when it is an end of both segments. For `a ≠ 0`, the images
of different vertices are different, so these points are the images of the vertices that the pairs
`{u, parent u}` and `{v, parent v}` share. For `a = 0`, all the vertices have the same image, and
both segments are reduced to it, even if the two pairs are disjoint. -/
theorem _root_.Isometry.treeSegment_parent_inter_treeSegment_parent {X : Type*} [MetricSpace X]
    {f : ScaledTree t a → X} (hf : Isometry f) {u v : TreeVertex t} (huv : u ≠ v) :
    treeSegment (f (.vertex t a (t.parent u))) (f (.vertex t a u)) ∩
        treeSegment (f (.vertex t a (t.parent v))) (f (.vertex t a v)) =
      {f (.vertex t a (t.parent u)), f (.vertex t a u)} ∩
        {f (.vertex t a (t.parent v)), f (.vertex t a v)} :=
  Subset.antisymm
    (fun _ hx ↦ ⟨hf.eq_or_eq_of_mem_treeSegment_parent huv hx.1 hx.2,
      hf.eq_or_eq_of_mem_treeSegment_parent huv.symm hx.2 hx.1⟩)
    (inter_subset_inter (pair_subset (left_mem_treeSegment _ _) (right_mem_treeSegment _ _))
      (pair_subset (left_mem_treeSegment _ _) (right_mem_treeSegment _ _)))

/-- **A plane tree is close to the tree coded by its contour function**: with edges of length
`a ≥ 0`, it is at Gromov–Hausdorff distance at most `a` from the tree coded by `a` times its contour
function. -/
theorem ghDist_scaledTree_codedTree_le (t : PlaneTree α) (ha : 0 ≤ a) :
    GromovHausdorff.ghDist (ScaledTree t a) (CodedTree (a • t.contourFunction)) ≤ a := by
  refine (GromovHausdorff.ghDist_le_hausdorffDist (ScaledTree.isometry_toCodedTree t ha)
    isometry_id).trans ?_
  rw [range_id, Metric.hausdorffDist]
  exact ENNReal.toReal_le_of_le_ofReal ha (ScaledTree.hausdorffEDist_range_toCodedTree_le t ha)

end TauCeti
