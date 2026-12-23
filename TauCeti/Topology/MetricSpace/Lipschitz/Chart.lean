/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Bi-Lipschitz charts on balls are open embeddings

A bi-Lipschitz chart `σ : V → X` of radius `ρ` and constant `C`
(`TauCeti.IsBiLipschitzChartOnBall`) is bi-Lipschitz on the ball `B_ρ(0)`, and `σ(B_ρ(0))` contains
the ball of radius `δ` about `σ y` whenever `‖y‖ + C δ ≤ ρ`. The last property makes the
restriction of `σ` to any open subset of `B_ρ(0)` an open map, so this restriction is an open
embedding (`TauCeti.IsBiLipschitzChartOnBall.isOpenEmbedding_domRestrict`). Being a bi-Lipschitz
chart is preserved by increasing the constant (`TauCeti.IsBiLipschitzChartOnBall.weaken`).
-/

public section

open Function Metric Set Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V]

/-- A map `σ` from a normed additive commutative group to a pseudometric space is a
bi-Lipschitz chart of radius `ρ` and constant `C` if it is bi-Lipschitz with constant `C` on
`B_ρ(0)` and the image of `B_ρ(0)` under `σ` contains the ball of radius `δ` about `σ y`
whenever `‖y‖ + C δ ≤ ρ`. -/
structure IsBiLipschitzChartOnBall {M : Type*} [PseudoMetricSpace M] (σ : V → M)
    (ρ C : ℝ) : Prop where
  /-- The parameters are controlled by the distance of the image points. -/
  norm_sub_le : ∀ ⦃y⦄, y ∈ ball (0 : V) ρ → ∀ ⦃y'⦄, y' ∈ ball (0 : V) ρ →
    ‖y - y'‖ ≤ C * dist (σ y) (σ y')
  /-- The parametrization is Lipschitz on the ball. -/
  dist_le : ∀ ⦃y⦄, y ∈ ball (0 : V) ρ → ∀ ⦃y'⦄, y' ∈ ball (0 : V) ρ →
    dist (σ y) (σ y') ≤ C * ‖y - y'‖
  /-- The image contains a ball of definite size about each of its points. -/
  ball_subset : ∀ ⦃y : V⦄ ⦃δ : ℝ⦄, ‖y‖ + C * δ ≤ ρ → ball (σ y) δ ⊆ σ '' ball 0 ρ

namespace IsBiLipschitzChartOnBall

variable {X : Type*} [PseudoMetricSpace X] {σ : V → X} {ρ C C' : ℝ}

/-- A bi-Lipschitz chart on a ball remains one for any larger constant. -/
theorem weaken (hσ : IsBiLipschitzChartOnBall σ ρ C) (hCC' : C ≤ C') :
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

/-- A bi-Lipschitz chart is an open embedding on its parameter ball. -/
theorem isOpenEmbedding_ball (hσ : IsBiLipschitzChartOnBall σ ρ C) :
    IsOpenEmbedding ((ball 0 ρ).domRestrict σ) := by
  obtain ⟨c, hc, hσ⟩ : ∃ c : ℝ, 0 < c ∧ IsBiLipschitzChartOnBall σ ρ c :=
    ⟨max C 1, lt_max_of_lt_right one_pos, hσ.weaken (le_max_left _ _)⟩
  have hLip : LipschitzWith c.toNNReal ((ball 0 ρ).domRestrict σ) := .of_dist_le_mul fun x y ↦ by
    simp only [Set.domRestrict_apply, Subtype.dist_eq]
    rw [Real.coe_toNNReal _ hc.le, dist_eq_norm x.val y.val]
    exact hσ.dist_le x.property y.property
  have hAnti : AntilipschitzWith c.toNNReal ((ball 0 ρ).domRestrict σ) :=
    .of_le_mul_dist fun x y ↦ by
      simp only [Set.domRestrict_apply, Subtype.dist_eq]
      rw [Real.coe_toNNReal _ hc.le, dist_eq_norm x.val y.val]
      exact hσ.norm_sub_le x.property y.property
  refine ⟨hAnti.isEmbedding hLip.continuous, ?_⟩
  rw [Set.range_domRestrict, Metric.isOpen_iff]
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(ρ - ‖y‖) / c, div_pos (sub_pos.2 (mem_ball_zero_iff.1 hy)) hc, hσ.ball_subset ?_⟩
  rw [mul_div_cancel₀ _ hc.ne']
  linarith

/-- The restriction of a bi-Lipschitz chart to any open subset of its parameter ball is an
open embedding. -/
theorem isOpenEmbedding_domRestrict (hσ : IsBiLipschitzChartOnBall σ ρ C) {U : Set V}
    (hU : IsOpen U) (hsub : U ⊆ ball 0 ρ) : IsOpenEmbedding (U.domRestrict σ) := by
  have hrestrict : (ball 0 ρ).domRestrict σ ∘ Set.inclusion hsub = U.domRestrict σ := by
    funext x
    calc
      ((ball 0 ρ).domRestrict σ ∘ Set.inclusion hsub) x =
          σ ↑(Set.inclusion hsub x) := by
        rw [Function.comp_apply, Set.domRestrict_apply]
      _ = σ (x : V) := congrArg σ (Set.coe_inclusion hsub x)
      _ = U.domRestrict σ x := (Set.domRestrict_apply σ U x).symm
  rw [← hrestrict]
  exact hσ.isOpenEmbedding_ball.comp
    (IsOpenEmbedding.inclusion hsub (hU.preimage continuous_subtypeVal))

end IsBiLipschitzChartOnBall

end TauCeti
