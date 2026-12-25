/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Contour
public import TauCeti.Combinatorics.Tree.Plane.ScaledTree

/-!
# Plane trees in the real trees coded by their contour functions

Let `t` be a plane tree with `n` vertices and contour function `C`, and let `a ≥ 0`. The real tree
`T_{a C}` coded by `a C` is made of segments of length `a`, one for each edge of `t`, glued along
the genealogy of `t`. Here this is stated for the vertices. The map that sends a vertex `u` to
`p_{a C}(b_u / (2(n - 1)))`, with `b_u` the step at which the depth-first walk first visits `u`, is
an isometry from the plane tree with edges of length `a` into `T_{a C}` (for `n = 1` the time is
read as `0`, and the only vertex is sent to the root), and every point of `T_{a C}` is at distance
at most `a` from the image of a vertex. The map sends the root to the root. Hence the two spaces are
at Gromov–Hausdorff distance at most `a`.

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
  formalization of the isometry and of the covering, for edges of length `1`. Here the edge length
  is any `a ≥ 0`, and both follow from the distance between any two steps of the walk.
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
step `k` of the walk, is at distance at most `a` from the image of a vertex at which this step
starts or ends. -/
theorem dist_proj_toCodedTree_vertex_le (ha : 0 ≤ a) {s : I} {k : ℕ}
    (hs : ((2 * (t.size - 1) : ℕ) : ℝ) * s ∈ Icc (k : ℝ) (k + 1)) {u : TreeVertex t}
    (hu : t.contourAddr k = u ∨ t.contourAddr (k + 1) = u) :
    dist (CodedTree.proj (a • t.contourFunction) s) (toCodedTree t ha (vertex t a u)) ≤ a := by
  have key {j : ℕ} (hj : j ≤ 2 * (t.size - 1)) (hjk : (j : ℝ) ∈ Icc (k : ℝ) (k + 1))
      (hu : t.contourAddr j = u) :
      dist (CodedTree.proj (a • t.contourFunction) s) (toCodedTree t ha (vertex t a u)) ≤ a := by
    rw [PlaneTree.contourAddr_def] at hu
    obtain rfl : ⟨_, t.contourAddresses_getD_mem_vertices j⟩ = u := Subtype.ext hu
    rw [toCodedTree_vertex_contourAddresses, CodedTree.dist_proj, codingDist_smul ha]
    exact mul_le_of_le_one_right ha
      (t.codingDist_contourFunction_le_one_of_mem_Icc hs (by rwa [PlaneTree.mul_contourTime hj]))
  have hk : k ≤ 2 * (t.size - 1) := by
    exact_mod_cast hs.1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) s.property.2)
  rcases hu with hu | hu
  · exact key hk (by simp) hu
  rcases hk.lt_or_eq with hk' | hk'
  · exact key hk' (by simp) hu
  · -- After its last step the walk stays at the root.
    refine key hk (by simp) (hu ▸ ?_)
    rw [t.contourAddr_eq_nil_of_le hk'.ge, t.contourAddr_eq_nil_of_le (by omega)]

/-- For `a ≥ 0`, the image of the vertices is at Hausdorff distance at most `a` from the whole tree
coded by `a` times the contour function. -/
theorem hausdorffEDist_range_toCodedTree_le (t : PlaneTree α) (ha : 0 ≤ a) :
    Metric.hausdorffEDist (range (toCodedTree t ha)) univ ≤ ENNReal.ofReal a := by
  refine Metric.hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, mem_univ _, by simp⟩) fun x _ ↦ ?_
  obtain ⟨u, hu⟩ := exists_dist_toCodedTree_vertex_le ha x
  exact ⟨_, mem_range_self _, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hu⟩

end ScaledTree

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
