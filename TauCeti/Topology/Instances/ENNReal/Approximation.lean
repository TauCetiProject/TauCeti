/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Operations
import TauCeti.Topology.Instances.ENNReal

/-!
# Lower bounds with arbitrarily small errors

A lower bound `(B - δ) * G ≤ T * (S + δ * N)` holding for every positive finite `δ` holds
without error when `G`, `T` and `N` are finite. This transfers estimates on approximating
functions to limits without changing their constants. The limit is taken by
`ENNReal.le_of_forall_pos_le_add_ofReal_mul`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- A lower bound with a loss of `δ` on the left and a linear error on the right
holds without either error if it holds for every positive finite `δ`. -/
theorem mul_le_mul_of_forall_sub_mul_le {B G T S N : ℝ≥0∞}
    (hG : G ≠ ∞) (hT : T ≠ ∞) (hN : N ≠ ∞)
    (h : ∀ δ : ℝ≥0, 0 < δ → (B - δ) * G ≤ T * (S + δ * N)) :
    B * G ≤ T * S := by
  refine le_of_forall_pos_le_add_ofReal_mul (C := G + T * N)
    (ENNReal.add_ne_top.mpr ⟨hG, ENNReal.mul_ne_top hT hN⟩) fun ε hε ↦ ?_
  rw [← ENNReal.ofNNReal_toNNReal]
  set δ := ε.toNNReal
  calc
    B * G ≤ ((B - δ) + δ) * G := mul_le_mul' le_tsub_add le_rfl
    _ = (B - δ) * G + δ * G := add_mul _ _ _
    _ ≤ T * (S + δ * N) + δ * G := add_le_add (h δ (Real.toNNReal_pos.2 hε)) le_rfl
    _ = T * S + δ * (G + T * N) := by simp only [mul_add]; ac_rfl

end ENNReal
