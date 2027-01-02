/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.EuclideanCone.Basic

/-!
# Uniqueness of cone cross-sections

A vertex-preserving isometry of Euclidean cones identifies the directions at unit radius.
The law of cosines recovers their distances truncated at π. Thus bases with all distances
at most π are isometric, including when both are empty.
-/

public noncomputable section

open Real TauCeti TauCeti.EuclideanCone

namespace IsometryEquiv

variable {Z W : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace W]
    (e : EuclideanCone Z ≃ᵢ EuclideanCone W) (he : e vertex = vertex)

include he in
/-- Restrict a pointed cone isometry to the directions at unit radius. -/
theorem exists_equiv_euclideanConeMk_one :
    ∃ f : Z ≃ W, ∀ z, e (EuclideanCone.mk 1 z) = EuclideanCone.mk 1 (f z) := by
  have h (z : Z) : ∃ w, e (EuclideanCone.mk 1 z) = EuclideanCone.mk 1 w := by
    rw [← radius_eq_iff_exists_mk zero_lt_one, ← dist_vertex_left, ← he, e.dist_eq]
    simp
  choose f hf using h
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro x y hxy
    have h : e (EuclideanCone.mk 1 x) = e (EuclideanCone.mk 1 y) := by rw [hf, hf, hxy]
    exact ((mk_eq_mk_iff zero_lt_one).mp (e.injective h)).2
  · intro w
    obtain ⟨x, hx⟩ := e.surjective (EuclideanCone.mk 1 w)
    have hd : dist vertex x = 1 := by
      rw [← e.dist_eq, he, hx]
      simp
    obtain ⟨z, rfl⟩ := (radius_eq_iff_exists_mk zero_lt_one).mp
      ((dist_vertex_left x).symm.trans hd)
    exact ⟨z, ((mk_eq_mk_iff zero_lt_one).mp ((hf z).symm.trans hx)).2⟩

include he in
/-- A pointed cone isometry recovers the base distances up to truncation at π. -/
theorem exists_equiv_euclideanConeMk_one_min_dist :
    ∃ f : Z ≃ W, (∀ z, e (EuclideanCone.mk 1 z) = EuclideanCone.mk 1 (f z)) ∧
      ∀ x y, min π (dist (f x) (f y)) = min π (dist x y) := by
  obtain ⟨f, hf⟩ := e.exists_equiv_euclideanConeMk_one he
  refine ⟨f, hf, fun x y ↦ ?_⟩
  apply injOn_cos ⟨le_min pi_nonneg dist_nonneg, min_le_left _ _⟩
    ⟨le_min pi_nonneg dist_nonneg, min_le_left _ _⟩
  have h := congrArg (fun r : ℝ ↦ r ^ 2) (e.dist_eq (EuclideanCone.mk 1 x) (EuclideanCone.mk 1 y))
  rw [hf, hf, dist_mk_mk_sq zero_le_one zero_le_one,
    dist_mk_mk_sq zero_le_one zero_le_one] at h
  linarith

include he in
/-- Normalized cross-sections of isometric pointed cones are isometric by the restriction
of the given isometry to the unit spheres. -/
theorem exists_isometryEquiv_euclideanConeMk_one (hZ : ∀ x y : Z, dist x y ≤ π)
    (hW : ∀ x y : W, dist x y ≤ π) :
    ∃ f : Z ≃ᵢ W, ∀ z, e (EuclideanCone.mk 1 z) = EuclideanCone.mk 1 (f z) := by
  obtain ⟨f, hf, hd⟩ := e.exists_equiv_euclideanConeMk_one_min_dist he
  refine ⟨⟨f, Isometry.of_dist_eq fun x y ↦ ?_⟩, hf⟩
  simpa only [Equiv.toFun_as_coe, min_eq_right (hZ x y), min_eq_right (hW (f x) (f y))] using
    hd x y

end IsometryEquiv
