/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.EuclideanCone.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Antipodes near a cone vertex

A local isometry chart at the vertex into a real seminormed space forces each direction
to have an opposite direction. In particular, a nonempty link of diameter less than π
rules out a locally Euclidean vertex.
-/

public section

open Real Metric
open scoped Topology

namespace TauCeti.EuclideanCone

variable {Z : Type*} [PseudoMetricSpace Z]

/-- The path via the vertex realizes the distance between two positive-radius points
exactly when the distance between their directions is at least π. -/
theorem dist_mk_mk_eq_add_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {z w : Z} :
    dist (mk r z) (mk s w) = r + s ↔ π ≤ dist z w := by
  refine ⟨fun h => ?_, dist_mk_mk_of_pi_le hr.le hs.le⟩
  have he := dist_mk_mk_sq hr.le hs.le z w
  rw [h] at he
  have hc : cos (min π (dist z w)) = -1 := by
    apply mul_left_cancel₀ (mul_pos hr hs).ne'
    nlinarith
  have hπ : min π (dist z w) = π :=
    injOn_cos ⟨le_min pi_nonneg dist_nonneg, min_le_left _ _⟩ ⟨pi_nonneg, le_rfl⟩
      (hc.trans cos_pi.symm)
  exact min_eq_left_iff.mp hπ

/-- If a neighbourhood of the vertex embeds isometrically into a real seminormed space
and its image contains a neighbourhood of the image vertex, every direction has an
antipode for the angular metric capped at π. -/
theorem exists_pi_le_dist_of_isometry_at_vertex
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (EuclideanCone Z)} (hU : U ∈ 𝓝 vertex) {f : U → E} (hf : Isometry f)
    (hV : Set.range f ∈ 𝓝 (f ⟨vertex, mem_of_mem_nhds hU⟩)) (z : Z) :
    ∃ w, π ≤ dist z w := by
  let o : U := ⟨vertex, mem_of_mem_nhds hU⟩
  obtain ⟨a, ha, hA⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨b, hb, hB⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min ha hb)
  have hd : dist (mk r z) vertex = r := by rw [dist_vertex_right, radius_mk, max_eq_left hr.le]
  let x : U := ⟨mk r z, hA (mem_ball.mpr (hd.trans_lt (lt_min_iff.mp hr').1))⟩
  have hx : dist (f o) (f x) = r := by rw [dist_comm, hf.dist_eq]; exact hd
  obtain ⟨y, hy⟩ := hB (mem_ball.mpr (show dist (Equiv.pointReflection (f o) (f x)) (f o) < b by
    rw [dist_pointReflection_left, hx]
    exact (lt_min_iff.mp hr').2))
  have hy' : dist (y : EuclideanCone Z) vertex = r := by
    change dist y o = r
    rw [← hf.dist_eq, hy, dist_pointReflection_left, hx]
  have hxy : dist (mk r z) (y : EuclideanCone Z) = r + r := by
    change dist x y = r + r
    rw [← hf.dist_eq, hy, dist_right_pointReflection ℝ, Real.norm_two, hx, two_mul]
  let : Nonempty Z := ⟨z⟩
  obtain ⟨s, hs, w, hw⟩ := exists_eq_mk (y : EuclideanCone Z)
  rw [hw, dist_vertex_right, radius_mk, max_eq_left hs] at hy'
  rw [hw, hy'] at hxy
  exact ⟨w, (dist_mk_mk_eq_add_iff hr hr).mp hxy⟩

end TauCeti.EuclideanCone
