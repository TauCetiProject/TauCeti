/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Density of the rational numbers in `[0, ∞]`

The images of the rational numbers under `ENNReal.ofReal` are dense in `[0, ∞]`
(`ENNReal.denseRange_ofReal_ratCast`). This is the analogue for `ℝ≥0∞` of Mathlib's
`EReal.denseRange_ratCast`.
-/

public section

open scoped ENNReal

/-- The rational numbers, mapped to `[0, ∞]` by `ENNReal.ofReal`, are dense in `[0, ∞]`. -/
theorem ENNReal.denseRange_ofReal_ratCast : DenseRange fun q : ℚ ↦ ENNReal.ofReal q :=
  dense_of_exists_between fun _ _ h ↦
    let ⟨q, _, h₁, h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
    ⟨_, Set.mem_range_self q, h₁, h₂⟩
