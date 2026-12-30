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

Short windows `(x, η]` to the right of `x` carry arbitrarily small variation.

Conversely, giving a function its right limit as value at the left endpoint `a` of `[a, b]` adds
nothing to its variation on `(a, b]`.

## Main results

* `BoundedVariationOn.tendsto_leftLim_of_mem_nhdsLT` and
  `BoundedVariationOn.tendsto_rightLim_of_mem_nhdsGT`: convergence to the one-sided limits.
* `BoundedVariationOn.exists_eVariationOn_Ioc_lt`: some window `(x, η]` has variation below any
  given positive bound.
* `eVariationOn.update_Icc_eq_Ioc`: filling in the right limit at the left endpoint does not
  change the variation.
-/

public section

open Filter Set
open scoped ENNReal Topology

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

/-- For a function of bounded variation on `[x, b]`, some short window `(x, η]` with `η ≤ b`
carries variation below any given positive bound. -/
theorem BoundedVariationOn.exists_eVariationOn_Ioc_lt {α E : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [PseudoEMetricSpace E] {f : α → E} {x b : α}
    [(𝓝[>] x).NeBot] (hxb : x < b) (hf : BoundedVariationOn f (Icc x b)) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ η ∈ Ioc x b, eVariationOn f (Ioc x η) < ε := by
  have h := (hf.tendsto_eVariationOn_Ioc_zero x).mono_left
    (nhdsWithin_mono _ (Ioc_subset_Icc_self : Ioc x b ⊆ Icc x b))
  rw [nhdsWithin_Ioc_eq_nhdsGT hxb] at h
  obtain ⟨η, hη, hlt⟩ := ((show ∀ᶠ y in 𝓝[>] x, y ∈ Ioc x b from Ioc_mem_nhdsGT hxb).and
    (h.eventually_lt_const hε)).exists
  refine ⟨η, hη, ?_⟩
  rwa [inter_eq_right.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hη.2))] at hlt

/-- If `f` tends to `l` at `a` from the right, then giving `f` the value `l` at `a` yields a
function whose variation on `[a, b]` is the variation of `f` on `(a, b]`. -/
theorem eVariationOn.update_Icc_eq_Ioc {α E : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [PseudoEMetricSpace E] {f : α → E} {a b : α} [(𝓝[>] a).NeBot]
    (hab : a < b) {l : E} (hl : Tendsto f (𝓝[>] a) (𝓝 l)) :
    eVariationOn (Function.update f a l) (Icc a b) = eVariationOn f (Ioc a b) := by
  have hIoc : Icc a b ∩ Ioi a = Ioc a b := by grind
  have hlim : Tendsto (Function.update f a l) (𝓝[Icc a b ∩ Ioi a] a) (𝓝 l) := by
    rw [hIoc, nhdsWithin_Ioc_eq_nhdsGT hab]
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Function.update_of_ne (ne_of_gt hx)]
  have hsplit := eVariationOn_on_inter_Ici_eq_Ioi_add_edist
    (by rwa [hIoc, nhdsWithin_Ioc_eq_nhdsGT hab]) (left_mem_Icc.2 hab.le) hlim
  rw [show Icc a b ∩ Ici a = Icc a b by grind, hIoc, Function.update_self, edist_self,
    add_zero] at hsplit
  exact hsplit.trans (eVariationOn.eq_of_eqOn fun x hx ↦ Function.update_of_ne hx.1.ne' _ _)
