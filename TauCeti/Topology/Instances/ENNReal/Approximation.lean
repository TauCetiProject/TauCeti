/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Operations
import TauCeti.Topology.Instances.ENNReal

/-!
# Bounds with arbitrarily small errors

A lower bound `(B - δ) * G ≤ T * (S + δ * N)` holding for every positive finite `δ` holds
without error when `G`, `T` and `N` are finite. Likewise, a comparison between approximants
passes to their limits with the same constant (`ENNReal.le_mul_of_forall_approx`).
Both estimates use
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

/-- A multiplicative estimate between approximants passes to their limits when the
errors are bounded by finite multiples of an arbitrarily small positive parameter.
Only the lower error for `x` and the upper error for `y` are needed. -/
theorem le_mul_of_forall_approx {x y C a b : ℝ≥0∞}
    (hC : C ≠ ∞) (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ r d : ℝ≥0∞,
      r ≤ C * d ∧ x ≤ r + a * δ ∧ d ≤ y + b * δ) : x ≤ C * y := by
  refine le_of_forall_pos_le_add_ofReal_mul (C := C * b + a) (by finiteness) fun ε hε ↦ ?_
  let δ := ENNReal.ofReal ε
  have hδ : δ ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨r, d, hrd, hx, hd⟩ := h δ hδ
  calc
    x ≤ r + a * δ := hx
    _ ≤ C * (y + b * δ) + a * δ :=
      add_le_add (hrd.trans (mul_le_mul' le_rfl hd)) le_rfl
    _ = C * y + δ * (C * b + a) := by ring

end ENNReal
