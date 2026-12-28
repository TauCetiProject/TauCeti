/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Regular.Basic
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.CWComplex.Classical.ClosedCell

/-!
# The sphere with one top cell is normal but not regular

The CW structure `TauCeti.sphereCWComplex` on the unit sphere `Sⁿ` has one `0`-cell and one
`n`-cell, whose characteristic map collapses the boundary sphere to the `0`-cell. For `n ≠ 0` it is
therefore not regular (`TauCeti.isRegular_sphereCWComplex_iff`), for instance for the circle with
one vertex and one edge. It is nevertheless normal (`TauCeti.isNormal_sphereCWComplex`), since its
closed cells are a point and the whole sphere. So the converse of
`Topology.RelCWComplex.IsRegular.isNormal` fails.
-/

public section

open Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)

/-- The CW structure on `Sⁿ` with one `0`-cell and one `n`-cell is regular only for `n = 0`. -/
theorem isRegular_sphereCWComplex_iff :
    letI := sphereCWComplex h
    IsRegular (sphere (0 : EuclideanSpace ℝ ι) 1) ↔ n = 0 := by
  let := sphereCWComplex h
  refine ⟨fun hC ↦ by_contra fun hn ↦ ?_, ?_⟩
  · -- The characteristic map of the top cell sends opposite boundary points to the pole.
    have : NeZero n := ⟨hn⟩
    let := uniqueCellSphereCWComplex h hn
    obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : Fin n → ℝ)).2 zero_le_one
    have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hxx : x = -x := hC.injOn_map n default (sphere_subset_closedBall hx)
      (by simp [hx']) (by
        rw [map_sphereCWComplex_of_ne_zero h hn, sphereTopCellMap_apply_of_norm_eq_one h hx',
          sphereTopCellMap_apply_of_norm_eq_one h ((norm_neg x).trans hx')])
    simp [self_eq_neg.1 hxx] at hx'
  · rintro rfl
    refine isRegular_iff.2 fun m i ↦ ?_
    obtain _ | m := m
    · exact injOn_of_subsingleton _ _
    · exact (isEmpty_cell_sphereCWComplex h (by lia)).elim i

/-- The CW structure on `Sⁿ` with one `0`-cell and one `n`-cell is normal. -/
theorem isNormal_sphereCWComplex :
    letI := sphereCWComplex h
    IsNormal (sphere (0 : EuclideanSpace ℝ ι) 1) := by
  let := sphereCWComplex h
  refine isNormal_iff.2 fun m i k j hij ↦ ?_
  by_cases hmn : m = n ∧ n ≠ 0
  · -- The closed top cell is the whole sphere.
    obtain ⟨rfl, hn⟩ := hmn
    intro y hy
    rw [closedCell, map_sphereCWComplex_of_ne_zero h hn]
    by_cases hpole : y = spherePole h
    · have : NeZero m := ⟨hn⟩
      obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : Fin m → ℝ)).2 zero_le_one
      exact ⟨x, sphere_subset_closedBall hx, hpole ▸
        sphereTopCellMap_apply_of_norm_eq_one h (mem_sphere_zero_iff_norm.1 hx)⟩
    · have hy' : y ∈ (sphereTopCellMap h).target :=
        (sphereTopCellMap_target h).superset ⟨openCell_subset_complex k j hy, hpole⟩
      exact ⟨_, ball_subset_closedBall
        ((sphereTopCellMap_source h).subset ((sphereTopCellMap h).map_target hy')),
        (sphereTopCellMap h).right_inv hy'⟩
  · obtain rfl : m = 0 := by
      by_contra hm
      have := finite_sphereCWComplex h
      have := RelCWComplex.FiniteType.finite_cell (C := sphere (0 : EuclideanSpace ℝ ι) 1)
        (D := ∅) m
      have hcard := nat_card_cell_sphereCWComplex h m
      rw [ite_eq_right hm, ite_eq_right (by grind)] at hcard
      exact (Nat.card_pos_iff.2 ⟨⟨i⟩, this⟩).ne' hcard
    exact openCell_subset_closedCell_zero hij

end TauCeti
