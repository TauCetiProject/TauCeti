/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Basic

/-!
# Growth of split displacements

If no scale is `-1`, a forward orbit in a compact set converges. Finitely many scales give
one geometric rate of contraction for all orbits that converge to the identity.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §9.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti.SplitCoordinates

variable {G E ι : Type*} [Group G] [TopologicalSpace G] [NormedRing E] [NormedAlgebra ℝ E]
  [Fintype ι] {D : G ≃ₜ* G} (C : SplitCoordinates D E ι)

theorem norm_coord_iterate (n : ℕ) (g : G) (i : ι) :
    ‖C.coord (D^[n] g) i‖ = |C.scale i| ^ n * ‖C.coord g i‖ := by
  rw [C.coord_iterate, norm_mul, norm_pow, Real.norm_eq_abs]

theorem tendsto_coord_iterate_of_abs_scale_lt_one (g : G) {i : ι} (hi : |C.scale i| < 1) :
    Tendsto (fun n ↦ C.coord (D^[n] g) i) atTop (𝓝 0) := by
  simp_rw [C.coord_iterate]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hi).mul_const
    (C.coord g i)

theorem norm_coord_iterate_le_of_abs_scale_le {b : ℝ} {i : ι} (hi : |C.scale i| ≤ b)
    (n : ℕ) (g : G) : ‖C.coord (D^[n] g) i‖ ≤ b ^ n * ‖C.coord g‖ := by
  rw [C.norm_coord_iterate]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg (C.scale i)) hi n)
    (norm_le_pi_norm _ _) (norm_nonneg _) (pow_nonneg ((abs_nonneg (C.scale i)).trans hi) n)

/-- A compact forward orbit converges if no scale gives an alternating coordinate. -/
theorem exists_tendsto_of_isCompact (hneg : ∀ i, C.scale i ≠ -1)
    {U : Set G} (hU : IsCompact U)
    (g : G) (h : ∀ n : ℕ, D^[n] g ∈ U) :
    ∃ c, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 c) := by
  let z (i : ι) := if |C.scale i| < 1 then 0 else C.coord g i
  have ht : Tendsto (fun n ↦ C.coord (D^[n] g)) atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i
    rcases lt_trichotomy (|C.scale i|) 1 with hi | hi | hi
    · simpa only [z, ite_eq_left hi] using C.tendsto_coord_iterate_of_abs_scale_lt_one g hi
    · have he := ((abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hi).resolve_right (hneg i)
      simp [z, he]
    · have hz : C.coord g i = 0 := by
        by_contra hne
        obtain ⟨M, hM⟩ := hU.exists_bound_of_continuousOn C.continuous_coord.continuousOn
        have hp := norm_pos_iff.mpr hne
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / ‖C.coord g i‖) hi
        rw [div_lt_iff₀ hp, ← C.norm_coord_iterate] at hn
        exact hn.not_ge ((norm_le_pi_norm _ _).trans (hM _ (h n)))
      simp [hz, z]
  have hz : z ∈ C.coord '' U := (hU.image C.continuous_coord).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun n ↦ mem_image_of_mem _ (h n))
  obtain ⟨c, _, he⟩ := hz
  rw [← he] at ht
  exact ⟨c, C.isEmbedding_coord.tendsto_nhds_iff.mpr ht⟩

/-- The contracting group is defined by zero neutral and expanding coordinates. -/
theorem tendsto_iterate_nhds_one_iff_coord_eq_zero (g : G) :
    Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1) ↔
      ∀ i, 1 ≤ |C.scale i| → C.coord g i = 0 := by
  rw [C.isEmbedding_coord.tendsto_nhds_iff, C.coord_one, tendsto_pi_nhds]
  constructor
  · intro h i hi
    have ht : Tendsto (fun n ↦ ‖C.coord (D^[n] g) i‖) atTop (𝓝 0) := by
      simpa using (h i).norm
    apply norm_le_zero_iff.mp
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n ↦ by
      rw [C.norm_coord_iterate]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hi)
  · intro h i
    rcases lt_or_ge (|C.scale i|) 1 with hi | hi
    · exact C.tendsto_coord_iterate_of_abs_scale_lt_one g hi
    · simp [h i hi]

/-- All stable displacements contract at rate `a` in the split coordinates. -/
def HasRate (a : ℝ) : Prop :=
  ∀ g : G, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1) →
    ∀ n : ℕ, ‖C.coord (D^[n] g)‖ ≤ a ^ n * ‖C.coord g‖

theorem hasRate_iff (a : ℝ) :
    C.HasRate a ↔
      ∀ g : G, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1) →
        ∀ n : ℕ, ‖C.coord (D^[n] g)‖ ≤ a ^ n * ‖C.coord g‖ := Iff.rfl

/-- One exponential rate works for every contracting displacement. -/
theorem exists_norm_coord_iterate_le_pow :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ C.HasRate a := by
  have h : ∀ᶠ a : ℝ in 𝓝[<] 1, ∀ i : ι, |C.scale i| < 1 → |C.scale i| ≤ a := by
    rw [eventually_all]
    intro i
    by_cases hi : |C.scale i| < 1
    · exact (eventually_ge_nhds hi).filter_mono nhdsWithin_le_nhds |>.mono fun _ he _ ↦ he
    · exact Eventually.of_forall fun _ hlt ↦ (hi hlt).elim
  have hpos : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a ∧ a < 1 :=
    ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨a, ⟨ha, ha1⟩, hall⟩ := (hpos.and h).exists
  refine ⟨a, ha, ha1, (C.hasRate_iff a).mpr fun g hg n ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rcases lt_or_ge (|C.scale i|) 1 with hi | hi
  · exact C.norm_coord_iterate_le_of_abs_scale_le (hall i hi) n g
  · rw [C.norm_coord_iterate, (C.tendsto_iterate_nhds_one_iff_coord_eq_zero g).mp hg i hi,
      norm_zero, mul_zero]
    positivity

/-- Any common upper bound on the absolute scales controls all forward iterates. -/
theorem norm_coord_iterate_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |C.scale i| ≤ b)
    (n : ℕ) (g : G) : ‖C.coord (D^[n] g)‖ ≤ b ^ n * ‖C.coord g‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i ↦ C.norm_coord_iterate_le_of_abs_scale_le (h i) n g

end TauCeti.SplitCoordinates
