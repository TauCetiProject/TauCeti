/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.EuclideanCone.Basic
public import Mathlib.Analysis.Normed.Group.AddTorsor

/-!
# Antipodes near a cone vertex

A local isometry chart at the vertex into a torsor over a seminormed abelian group, such as a
Euclidean space, forces each direction to have another at distance at least `π`. In particular, a
nonempty link of diameter less than `π` rules out a locally Euclidean vertex.
-/

public section

open Real Metric
open scoped Topology

namespace TauCeti.EuclideanCone

variable {Z : Type*} [PseudoMetricSpace Z]

/-- If a neighbourhood of the vertex embeds isometrically into a torsor over a seminormed abelian
group, for example a real normed space or an affine space over one, and its image contains a
neighbourhood of the image vertex, then every direction has another at distance at least `π`. -/
theorem exists_pi_le_dist_of_isometry_at_vertex
    {E P : Type*} [SeminormedAddCommGroup E] [PseudoMetricSpace P] [NormedAddTorsor E P]
    {U : Set (EuclideanCone Z)} (hU : U ∈ 𝓝 vertex) {f : U → P} (hf : Isometry f)
    (hV : Set.range f ∈ 𝓝 (f ⟨vertex, mem_of_mem_nhds hU⟩)) (z : Z) :
    ∃ w, π ≤ dist z w := by
  let o : U := ⟨vertex, mem_of_mem_nhds hU⟩
  obtain ⟨a, ha, hA⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨b, hb, hB⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (half_pos ha) hb)
  obtain ⟨hra, hrb⟩ := lt_min_iff.mp hr'
  have hd {t : ℝ} (ht : 0 ≤ t) : dist (mk t z) vertex = t := by
    rw [dist_vertex_right, radius_mk, max_eq_left ht]
  let p : U := ⟨mk r z, hA (mem_ball.mpr (by rw [hd hr.le]; linarith))⟩
  let q : U := ⟨mk (r + r) z, hA (mem_ball.mpr (by rw [hd (by positivity)]; linarith))⟩
  -- The isometry `x ↦ (f p -ᵥ x) +ᵥ f o` swaps `f o` and `f p`; it sends `f q` to an antipode.
  have hdist (x y : U) :
      dist ((f p -ᵥ f x) +ᵥ f o) ((f p -ᵥ f y) +ᵥ f o) =
        dist (x : EuclideanCone Z) (y : EuclideanCone Z) := by
    simp only [dist_vadd_cancel_right, dist_vsub_cancel_left, hf.dist_eq, Subtype.dist_eq]
  have hqp : dist (q : EuclideanCone Z) (p : EuclideanCone Z) = r := by
    rw [dist_mk_mk_same (by positivity) hr.le, add_sub_cancel_right, abs_of_pos hr]
  have ho : dist ((f p -ᵥ f q) +ᵥ f o) (f o) = r := by
    simpa only [vsub_self, zero_vadd] using (hdist q p).trans hqp
  have hp : dist (f p) ((f p -ᵥ f q) +ᵥ f o) = r + r := by
    have hoq : dist (o : EuclideanCone Z) (q : EuclideanCone Z) = r + r :=
      (dist_comm _ _).trans (hd (add_nonneg hr.le hr.le))
    simpa only [vsub_vadd] using (hdist o q).trans hoq
  obtain ⟨y, hy⟩ := hB (mem_ball.mpr (ho.trans_lt hrb))
  rw [← hy, hf.dist_eq, Subtype.dist_eq] at ho hp
  let : Nonempty Z := ⟨z⟩
  obtain ⟨s, hs, w, hw⟩ := exists_eq_mk (y : EuclideanCone Z)
  rw [hw, dist_vertex_right, radius_mk, max_eq_left hs] at ho
  rw [hw, ho] at hp
  exact ⟨w, (dist_mk_mk_eq_add_iff hr hr).mp hp⟩

end TauCeti.EuclideanCone
