/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Topology.MetricSpace.Coarse.Embedding

/-!
# Horizontal slices of ℓ¹ products

A horizontal slice is isometric to the first factor. For nonempty first factor it is
coarsely dense exactly when the second factor is bounded. In particular the integer
axis in the taxicab plane gives a coarse embedding that is not a coarse equivalence.
-/

public section

open WithLp

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Fixing the second coordinate gives an isometry for the sum metric. -/
theorem isometry_toLp_one_slice (y : Y) :
    Isometry (fun x : X ↦ toLp 1 (x, y)) := by
  refine Isometry.of_dist_eq fun x x' ↦ ?_
  simp [prod_dist_eq_add (p := 1) (by simp)]

/-- A horizontal slice is a coarse equivalence precisely when the first factor is empty
or the second is bounded. -/
theorem isCoarseEquivalence_toLp_one_slice_iff (y : Y) :
    IsCoarseEquivalence (fun x : X ↦ toLp 1 (x, y)) ↔
      IsEmpty X ∨ Bornology.IsBounded (Set.univ : Set Y) := by
  rw [isCoarseEquivalence_iff, and_iff_right (isometry_toLp_one_slice y).isCoarseEmbedding,
    isBounded_iff_subset_closedBall y]
  constructor
  · intro h
    cases isEmpty_or_nonempty X with
    | inl hX => exact Or.inl hX
    | inr hX =>
      obtain ⟨D, hD⟩ := h
      refine Or.inr ⟨D, fun z _ ↦ ?_⟩
      obtain ⟨x, hx⟩ := hD (toLp 1 (hX.some, z))
      rw [mem_closedBall, dist_comm]
      exact (dist_snd_le _ _).trans hx
  · rintro (hX | ⟨D, hD⟩)
    · exact ⟨0, fun z ↦ isEmptyElim z.fst⟩
    · refine ⟨D, fun z ↦ ⟨z.fst, ?_⟩⟩
      simpa [prod_dist_eq_add (p := 1) (by simp), dist_comm y] using
        (show dist z.snd y ≤ D from hD (Set.mem_univ z.snd))

/-- The integer axis embeds coarsely in the ℓ¹ integer plane but misses points
arbitrarily far from its image. -/
theorem int_axis_coarse :
    IsCoarseEmbedding (fun n : ℤ ↦ toLp 1 (n, (0 : ℤ))) ∧
      ¬ IsCoarseEquivalence (fun n : ℤ ↦ toLp 1 (n, (0 : ℤ))) := by
  refine ⟨(isometry_toLp_one_slice _).isCoarseEmbedding, ?_⟩
  rw [isCoarseEquivalence_toLp_one_slice_iff, isBounded_iff_subset_closedBall (0 : ℤ)]
  rintro (h | ⟨D, hD⟩)
  · exact h.false 0
  obtain ⟨n, hn⟩ := exists_nat_gt D
  exact hn.not_ge (by simpa using mem_closedBall.mp (hD (Set.mem_univ (n : ℤ))))

end Metric
