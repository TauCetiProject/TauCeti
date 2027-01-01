/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Extended-real functions with a one-sided Lipschitz estimate

Mathlib's `LipschitzOnWith.of_le_add_mul` shows that a real function `f` with
`f y ≤ f z + K * dist y z` for all `y`, `z` in a set `s` is `K`-Lipschitz on `s`. This file has the
version for `f : X → EReal`, where the estimate also shows that `f` is real-valued on `s` as soon as
it is finite at one point of `s`.

## Main results

* `EReal.eq_coe_toReal_and_lipschitzOnWith_of_le_add_mul`: such a function is real-valued on `s`,
  and its real part is `K`-Lipschitz on `s`.
-/

public section

open scoped NNReal

namespace EReal

/-- If `f : X → EReal` satisfies `f y ≤ f z + K * dist y z` for all `y`, `z` in a set `s` and is
finite at some point of `s`, then `f` is real-valued on `s` and its real part is `K`-Lipschitz
on `s`. -/
theorem eq_coe_toReal_and_lipschitzOnWith_of_le_add_mul {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {s : Set X} {K : ℝ≥0} {x : X} (hx : x ∈ s) (hb : f x ≠ ⊥) (ht : f x ≠ ⊤)
    (h : ∀ y ∈ s, ∀ z ∈ s, f y ≤ f z + ((K * dist y z : ℝ) : EReal)) :
    (∀ y ∈ s, f y = (f y).toReal) ∧ LipschitzOnWith K (fun y ↦ (f y).toReal) s := by
  have hreal (y : X) (hy : y ∈ s) : f y = (f y).toReal := by
    refine (coe_toReal (fun htop ↦ ?_) fun hbot ↦ ?_).symm
    · have := h y hy x hx
      rw [htop, top_le_iff, add_eq_top_iff_eq_top_left (coe_ne_bot _) (coe_ne_top _)] at this
      exact ht this
    · have := h x hx y hy
      rw [hbot, bot_add, le_bot_iff] at this
      exact hb this
  refine ⟨hreal, LipschitzOnWith.of_le_add_mul K fun y hy z hz ↦ ?_⟩
  have h := h y hy z hz
  rwa [hreal y hy, hreal z hz, ← coe_add, EReal.coe_le_coe_iff] at h

end EReal
