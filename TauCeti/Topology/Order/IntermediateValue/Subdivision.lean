/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Bounds by cutting an interval where a continuous function grows by a fixed amount

Let `f x y` be additive over adjacent subintervals of `[a, b]`, such as an integral over
`[x, y]`, and let `W` be continuous on `[a, b]`, such as the integral of a nonnegative density
below a height. If `‖f x y‖ ≤ C` whenever `W` grows by at most `δ` from `x` to `y`, then the
intermediate value theorem cuts every interval on which `W` grows by at most `(n + 1) δ` into
`n + 1` such pieces, so that `‖f x y‖ ≤ (n + 1) C` there.

## Main results

* `TauCeti.norm_le_mul_of_forall_sub_le`: the bound `(n + 1) C`.
-/

public section

open Set

namespace TauCeti

/-- **Cutting by the growth of a continuous function.** Let `f x y` be additive over adjacent
subintervals of `[a, b]`, and let `W` be a continuous function on `[a, b]`, such as the energy of
the part of a cylinder below a height. If `‖f x y‖ ≤ C` whenever `W` grows by at most `δ` from `x`
to `y`, then `‖f x y‖ ≤ (n + 1) C` whenever it grows by at most `(n + 1) δ`. -/
theorem norm_le_mul_of_forall_sub_le {G : Type*} [NormedAddCommGroup G]
    {f : ℝ → ℝ → G} {W : ℝ → ℝ} {a b δ C : ℝ}
    (hadd : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, ∀ y ∈ Icc x z, f x y + f y z = f x z)
    (hW : ContinuousOn W (Icc a b))
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → W y - W x ≤ δ → ‖f x y‖ ≤ C) (n : ℕ) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → W y - W x ≤ (n + 1) * δ → ‖f x y‖ ≤ (n + 1) * C := by
  have hn : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  rcases lt_or_ge δ 0 with hδ | hδ
  · -- For `δ < 0` the growth `(n + 1) δ` is at most `δ`, and `C ≥ 0` wherever the bound applies.
    intro x hx y hy hxy hW
    have h' := h x hx y hy hxy (hW.trans (by nlinarith))
    exact h'.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h') hn)
  clear hn
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro x hx y hy hxy hWxy
    push_cast at hWxy ⊢
    have hC : 0 ≤ C := (norm_nonneg _).trans (h x hx x hx le_rfl (by simpa using hδ))
    rcases le_or_gt (W y - W x) δ with hle | hlt
    · exact (h x hx y hy hxy hle).trans
        (le_mul_of_one_le_left hC (by linarith [n.cast_nonneg (α := ℝ)]))
    -- Cut at a height where `W` has grown by exactly `δ`.
    obtain ⟨c, hc, hWc⟩ := intermediate_value_Icc hxy (hW.mono (Icc_subset_Icc hx.1 hy.2))
      (show W x + δ ∈ Icc (W x) (W y) from ⟨by linarith, by linarith⟩)
    have hcab : c ∈ Icc a b := ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
    rw [← hadd x hx y hy c hc]
    calc ‖f x c + f c y‖ ≤ ‖f x c‖ + ‖f c y‖ := norm_add_le _ _
      _ ≤ C + (n + 1) * C :=
          add_le_add (h x hx c hcab hc.1 (by linarith)) (ih c hcab y hy hc.2 (by linarith))
      _ = (n + 1 + 1) * C := by ring

end TauCeti
