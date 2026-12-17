/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Growth

/-!
# Quantitative bounds in split coordinates

On a compact set of representatives, left translation changes the
coordinates by at most a constant times the displacement. Conversely,
a coordinate difference controls the relative group displacement.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
  Proposition 9.3 and its remark, pp. 381–383.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti.SplitCoordinates

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [NormedRing E] [NormedAlgebra ℝ E]
  [Fintype ι] {D : G ≃ₜ* G} (C : SplitCoordinates D E ι)

theorem coord_sub (y x : G) :
    C.coord y - C.coord x = C.e (C.ρ y - C.ρ x) := by
  rw [coord_apply, coord_apply, ← map_sub, sub_sub_sub_cancel_right]

theorem norm_sub_le_coord (y x : G) :
    ‖C.ρ y - C.ρ x‖ ≤ ‖C.e.symm.toContinuousLinearMap‖ * ‖C.coord y - C.coord x‖ := by
  rw [C.coord_sub]
  simpa only [ContinuousLinearEquiv.coe_coe, C.e.symm_apply_apply] using
    C.e.symm.toContinuousLinearMap.le_opNorm (C.e (C.ρ y - C.ρ x))

theorem norm_coord_sub_le (y x : G) :
    ‖C.coord y - C.coord x‖ ≤ ‖C.e.toContinuousLinearMap‖ * ‖C.ρ y - C.ρ x‖ := by
  rw [C.coord_sub]
  exact C.e.toContinuousLinearMap.le_opNorm _

/-- Right translations by elements of a compact set have a common Lipschitz bound
in split coordinates. -/
theorem exists_norm_coord_mul_sub_le {K : Set G} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ u v : G,
      ‖C.coord (u * x) - C.coord (v * x)‖ ≤ M * ‖C.coord u - C.coord v‖ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn C.embedding.continuous.continuousOn
  let M := ‖C.e.toContinuousLinearMap‖ * ‖C.e.symm.toContinuousLinearMap‖ * |B|
  refine ⟨M + 1, by unfold M; positivity, fun x hx u v ↦ ?_⟩
  refine (C.norm_coord_sub_le _ _).trans ?_
  rw [map_mul, map_mul, ← sub_mul]
  calc
    _ ≤ ‖C.e.toContinuousLinearMap‖ *
          ((‖C.e.symm.toContinuousLinearMap‖ * ‖C.coord u - C.coord v‖) * |B|) :=
      mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul (C.norm_sub_le_coord u v) ((hB x hx).trans (le_abs_self _))
          (norm_nonneg _) (by positivity))) (norm_nonneg _)
    _ = M * ‖C.coord u - C.coord v‖ := by unfold M; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- The variation under translation is uniform on a compact set. -/
theorem exists_mul_bound {K : Set G} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ w : G,
      ‖C.coord (w * x) - C.coord x‖ ≤ M * ‖C.coord w‖ := by
  obtain ⟨M, hM, h⟩ := C.exists_norm_coord_mul_sub_le hK
  exact ⟨M, hM, fun x hx w ↦ by simpa using h x hx w 1⟩

variable [ContinuousInv G]

/-- Coordinate differences control relative displacements on a compact set. -/
theorem exists_div_bound {K : Set G} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ y : G,
      ‖C.coord (y / x)‖ ≤ M * ‖C.coord y - C.coord x‖ := by
  obtain ⟨M, hM, h⟩ := C.exists_norm_coord_mul_sub_le (hK.image continuous_inv)
  exact ⟨M, hM, fun x hx y ↦ by
    simpa [div_eq_mul_inv] using h x⁻¹ (mem_image_of_mem _ hx) y x⟩

/-- At depth `k`, one mesh controls all displacements through time `k - 1`. -/
theorem exists_mesh_scale {K U : Set G} (hK : IsCompact K) (hU : U ∈ 𝓝 1) :
    ∃ q : ℕ, 1 < q ∧ ∀ x ∈ K, ∀ y : G, ∀ k : ℕ,
      (∀ i, |C.coord y i - C.coord x i| < ((q : ℝ) ^ k)⁻¹) →
      ∀ j < k, D^[j] (y / x) ∈ U := by
  obtain ⟨M, hM, hdiv⟩ := C.exists_div_bound hK
  obtain ⟨δ, hδ, hball⟩ := C.exists_coord_ball hU
  obtain ⟨b, hb⟩ := (finite_range C.scale).bddAbove
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 (max b (M / δ)))
  rw [max_lt_iff, max_lt_iff] at hq
  have hq1 : 1 < q := by exact_mod_cast hq.1
  have hscale (i : ι) : C.scale i ≤ (q : ℝ) := (hb (mem_range_self i)).trans hq.2.1.le
  have hMq : M < δ * q := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hq.2.2
  refine ⟨q, hq1, fun x hx y k hxy j hj ↦ hball _ ?_⟩
  have hnorm : ‖C.coord y - C.coord x‖ ≤ ((q : ℝ) ^ k)⁻¹ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun i ↦ (hxy i).le
  refine (C.norm_iterate_le (by positivity) hscale _ _).trans_lt ?_
  have hpow : (q : ℝ) ^ (j + 1) ≤ (q : ℝ) ^ k := pow_le_pow_right₀ hq.1.le hj
  calc
    _ ≤ (q : ℝ) ^ j * (M * ((q : ℝ) ^ k)⁻¹) :=
      mul_le_mul_of_nonneg_left ((hdiv x hx y).trans (mul_le_mul_of_nonneg_left hnorm hM.le))
        (by positivity)
    _ < δ := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      calc
        _ < (q : ℝ) ^ j * (δ * q) := mul_lt_mul_of_pos_left hMq (by positivity)
        _ = δ * (q : ℝ) ^ (j + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hδ.le

end TauCeti.SplitCoordinates
