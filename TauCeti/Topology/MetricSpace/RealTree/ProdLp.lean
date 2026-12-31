/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Topology.MetricSpace.CATZero.Product

/-!
# Rectangles in finite-exponent products

The diagonals of a nondegenerate coordinate rectangle in an ℓᵖ product, for finite p,
are strictly longer than either side. This obstructs Gromov's four-point condition
even when both factors are real trees.
-/

public section

namespace TauCeti

open WithLp

/-- An ℓᵖ product of pseudometric spaces fails the four-point condition for finite `p`
as soon as each factor contains two points at positive distance. -/
theorem not_fourPointCondition_withLp_prod {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {x x' : X} {y y' : Y} (hx : 0 < dist x x') (hy : 0 < dist y y') :
    ¬ FourPointCondition (WithLp p (X × Y)) := by
  intro h
  have hp' : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  have hd := h.dist_add_dist_le_max (toLp p (x, y)) (toLp p (x', y'))
    (toLp p (x', y)) (toLp p (x, y'))
  simp only [prod_dist_eq_add hp', toLp_fst, toLp_snd, dist_self, Real.zero_rpow hp'.ne',
    dist_comm x' x, dist_comm y' y, add_zero, zero_add] at hd
  apply hd.not_gt
  have hx' := Real.rpow_pos_of_pos hx p.toReal
  have hy' := Real.rpow_pos_of_pos hy p.toReal
  have h₁ := Real.rpow_lt_rpow hx'.le (lt_add_of_pos_right _ hy') (one_div_pos.mpr hp')
  have h₂ := Real.rpow_lt_rpow hy'.le (lt_add_of_pos_left _ hx') (one_div_pos.mpr hp')
  exact max_lt (add_lt_add h₁ h₁) (add_lt_add h₂ h₂)

/-- The unit square witnesses that a CAT(0) space can fail the four-point condition. -/
example : IsCATZeroSpace (WithLp 2 (ℝ × ℝ)) ∧ ¬ FourPointCondition (WithLp 2 (ℝ × ℝ)) := by
  have h : 0 < dist (0 : ℝ) 1 := dist_pos.mpr zero_ne_one
  exact ⟨inferInstance, not_fourPointCondition_withLp_prod (by simp) h h⟩

end TauCeti
