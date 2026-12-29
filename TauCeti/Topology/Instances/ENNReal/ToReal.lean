/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.ENNReal

/-!
# Real parts of families that approach a value of `[0, ∞]` from both sides

Norms and seminorms with values in `[0, ∞]`, such as `eLpNorm`, satisfy the triangle inequality,
so if `wᵢ → 0` bounds the size of `xᵢ - x`, the values `aᵢ` at `xᵢ` and `b` at `x` satisfy
`aᵢ ≤ b + wᵢ` and `b ≤ aᵢ + wᵢ`. Then `aᵢ → b` (`TauCeti.tendsto_of_le_add_of_le_add`), and also
`aᵢ.toReal → b.toReal` (`TauCeti.tendsto_toReal_of_le_add_of_le_add`), even when `b = ∞`: then
eventually `aᵢ = ∞`, so both real parts are eventually `0`. This is the continuity of real-valued
quantities such as `∫ |f|^p`, which are `0` where the underlying norm is infinite.
-/

public section

open Filter
open scoped ENNReal Topology

namespace TauCeti

/-- In `ℝ≥0∞`, if `aᵢ` is within `wᵢ` of `b` from both sides and `wᵢ → 0`, then the real parts
converge, `aᵢ.toReal → b.toReal`. For `b = ∞` both sides are eventually `0`. -/
theorem tendsto_toReal_of_le_add_of_le_add {ι : Type*} {l : Filter ι} {a w : ι → ℝ≥0∞}
    {b : ℝ≥0∞} (hw : Tendsto w l (𝓝 0)) (hle : ∀ᶠ i in l, a i ≤ b + w i)
    (hge : ∀ᶠ i in l, b ≤ a i + w i) : Tendsto (fun i ↦ (a i).toReal) l (𝓝 b.toReal) := by
  rcases eq_or_ne b ∞ with rfl | hb
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hge, hw.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi hwi
    have : a i = ∞ := by
      by_contra ha
      exact (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 ha, hwi⟩).not_ge hi
    rw [this]
  · exact (ENNReal.tendsto_toReal hb).comp (tendsto_of_le_add_of_le_add hw hle hge)

end TauCeti
