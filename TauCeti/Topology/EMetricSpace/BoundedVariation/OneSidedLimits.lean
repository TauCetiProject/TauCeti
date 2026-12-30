/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# One-sided limits of functions of locally bounded variation

A function of bounded variation on a set `s` has one-sided limits within `s` at every point.
If `s` is a one-sided neighbourhood of `x`, this limit is the one-sided limit
`Function.leftLim f x` or `Function.rightLim f x`, and `f` tends to it. Only the behaviour of `f`
near `x` matters, so bounded variation on a neighbourhood of `x`, such as `[x - δ, x + δ]`, is
enough.
-/

public section

open Filter Set
open scoped Topology

namespace BoundedVariationOn

variable {α E : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [PseudoEMetricSpace E]
  [CompleteSpace E] {f : α → E} {s : Set α} {x : α}

/-- A function of bounded variation on a left neighbourhood of `x` tends to its left limit at
`x`. -/
theorem tendsto_leftLim_of_mem_nhdsLT (hf : BoundedVariationOn f s) (hs : s ∈ 𝓝[<] x) :
    Tendsto f (𝓝[<] x) (𝓝 (Function.leftLim f x)) := by
  obtain ⟨l, hl⟩ := hf.exists_tendsto_left x
  rw [nhdsWithin_inter_of_mem hs] at hl
  exact tendsto_leftLim_of_tendsto ⟨l, hl⟩

/-- A function of bounded variation on a right neighbourhood of `x` tends to its right limit at
`x`. -/
theorem tendsto_rightLim_of_mem_nhdsGT (hf : BoundedVariationOn f s) (hs : s ∈ 𝓝[>] x) :
    Tendsto f (𝓝[>] x) (𝓝 (Function.rightLim f x)) := by
  obtain ⟨l, hl⟩ := hf.exists_tendsto_right x
  rw [nhdsWithin_inter_of_mem hs] at hl
  exact tendsto_rightLim_of_tendsto ⟨l, hl⟩

end BoundedVariationOn
