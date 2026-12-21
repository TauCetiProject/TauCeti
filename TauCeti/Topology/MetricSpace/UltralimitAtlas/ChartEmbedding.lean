/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.UltralimitAtlas

/-!
# Bi-Lipschitz charts on balls are open embeddings

A bi-Lipschitz chart `σ : V → X` of radius `ρ` and constant `C`
(`TauCeti.IsBiLipschitzChartOnBall`) is bi-Lipschitz on the ball `B_ρ(0)`, and its image
contains a ball of radius `δ` about `σ y` whenever `‖y‖ + C δ ≤ ρ`. The last property makes the
restriction of `σ` to any open subset of `B_ρ(0)` an open map, so this restriction is an open
embedding (`TauCeti.IsBiLipschitzChartOnBall.isOpenEmbedding_restrict`). Being a bi-Lipschitz
chart is preserved by increasing the constant (`TauCeti.IsBiLipschitzChartOnBall.mono`).
-/

public section

open Function Metric Set Topology

namespace TauCeti.IsBiLipschitzChartOnBall

variable {V X : Type*} [NormedAddCommGroup V] [PseudoMetricSpace X] {σ : V → X} {ρ C C' : ℝ}

/-- A bi-Lipschitz chart on a ball remains one for any larger constant. -/
theorem mono (hσ : IsBiLipschitzChartOnBall σ ρ C) (hCC' : C ≤ C') :
    IsBiLipschitzChartOnBall σ ρ C' where
  norm_sub_le _ hy _ hy' :=
    (hσ.norm_sub_le hy hy').trans (mul_le_mul_of_nonneg_right hCC' dist_nonneg)
  dist_le _ hy _ hy' :=
    (hσ.dist_le hy hy').trans (mul_le_mul_of_nonneg_right hCC' (norm_nonneg _))
  ball_subset y δ hδ := by
    rcases le_or_gt δ 0 with hδ₀ | hδ₀
    · rw [ball_eq_empty.2 hδ₀]
      exact empty_subset _
    · exact hσ.ball_subset ((add_le_add_right (mul_le_mul_of_nonneg_right hCC' hδ₀.le) _).trans hδ)

/-- The restriction of a bi-Lipschitz chart on a ball to an open subset of the ball is an open
embedding. -/
theorem isOpenEmbedding_restrict (hσ : IsBiLipschitzChartOnBall σ ρ C) {U : Set V}
    (hU : IsOpen U) (hsub : U ⊆ ball 0 ρ) : IsOpenEmbedding (U.domRestrict σ) := by
  obtain ⟨c, hc, hσ⟩ : ∃ c : ℝ, 0 < c ∧ IsBiLipschitzChartOnBall σ ρ c :=
    ⟨max C 1, lt_max_of_lt_right one_pos, hσ.mono (le_max_left _ _)⟩
  have hLip : LipschitzWith c.toNNReal (U.domRestrict σ) := .of_dist_le_mul fun x y ↦ by
    change dist (σ x) (σ y) ≤ (c.toNNReal : ℝ) * dist x.val y.val
    rw [Real.coe_toNNReal _ hc.le, dist_eq_norm x.val y.val]
    exact hσ.dist_le (hsub x.property) (hsub y.property)
  have hAnti : AntilipschitzWith c.toNNReal (U.domRestrict σ) := .of_le_mul_dist fun x y ↦ by
    change dist x.val y.val ≤ (c.toNNReal : ℝ) * dist (σ x) (σ y)
    rw [Real.coe_toNNReal _ hc.le, dist_eq_norm x.val y.val]
    exact hσ.norm_sub_le (hsub x.property) (hsub y.property)
  refine ⟨hAnti.isEmbedding hLip.continuous, Metric.isOpen_iff.2 ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU y y.property
  have hy : y.val ∈ ball (0 : V) ρ := hsub y.property
  let δ := min (ρ - ‖y.val‖) ε / c
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.2 (mem_ball_zero_iff.1 hy)) hε) hc
  have hprod : c * δ = min (ρ - ‖y.val‖) ε := by
    dsimp only [δ]
    field_simp
  have hfit : ‖y.val‖ + c * δ ≤ ρ := by
    rw [hprod]
    linarith [min_le_left (ρ - ‖y.val‖) ε]
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, hwz⟩ := hσ.ball_subset hfit hz
  have hnorm := hσ.norm_sub_le hw hy
  rw [hwz, ← dist_eq_norm] at hnorm
  have hwU := hεU (mem_ball.2 (hnorm.trans_lt
    ((mul_lt_mul_of_pos_left (mem_ball.1 hz) hc).trans_le (hprod.le.trans (min_le_right _ _)))))
  exact ⟨⟨w, hwU⟩, hwz⟩

end TauCeti.IsBiLipschitzChartOnBall
