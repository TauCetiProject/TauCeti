/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Semicontinuity of the infimum over a ball

For a function `H` on a pseudometric space with values in a complete linear order, the infimum of
`H` over the ball `ball x t` is an upper semicontinuous function of the centre `x` and the radius
`t` together, without any assumption on `H` (`Metric.upperSemicontinuous_biInf_ball`).
-/

public section

namespace Metric

/-- For every `H : X → β` with values in a complete linear order, `(x, t) ↦ ⨅ y ∈ ball x t, H y` is
upper semicontinuous on `X × ℝ`. -/
theorem upperSemicontinuous_biInf_ball {X β : Type*} [PseudoMetricSpace X] [CompleteLinearOrder β]
    (H : X → β) : UpperSemicontinuous fun p : X × ℝ ↦ ⨅ y ∈ ball p.1 p.2, H y := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro s
  have hEq : (fun p : X × ℝ ↦ ⨅ y ∈ ball p.1 p.2, H y) ⁻¹' Set.Iio s =
      ⋃ (y : X) (_ : H y < s), {p : X × ℝ | dist y p.1 < p.2} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iio, iInf_lt_iff, Set.mem_iUnion, exists_prop, mem_ball,
      Set.mem_ofPred_eq, and_comm]
  rw [hEq]
  exact isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦
    isOpen_lt (continuous_const.dist continuous_fst) continuous_snd

end Metric
