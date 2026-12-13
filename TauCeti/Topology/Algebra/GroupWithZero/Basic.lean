/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Pole criterion for continuity

A function `f` for which a factor `g` tending to `0` makes `g * f` tend to a nonzero limit is not
continuous at the point. This needs only a Hausdorff multiplication with continuous product and an
absorbing zero.

## Main results

* `TauCeti.not_continuousAt_of_tendsto_zero_of_tendsto_mul`: the criterion along a nontrivial
  filter `l ≤ 𝓝 a`.
* `TauCeti.not_continuousAt_of_tendsto_mul_nhdsNE`: the criterion along the punctured
  neighbourhoods of a non-isolated point `a` (at an isolated point the punctured filter is trivial,
  the limit hypothesis holds vacuously, and every function is continuous).
-/

public section

namespace TauCeti

open Filter Topology

/-- Pole criterion: if `g` tends to `0` along a nontrivial filter `l` finer than the neighbourhoods
of `a`, while `g * f` tends to a nonzero limit along `l`, then `f` is not continuous at `a`,
whatever value it takes there. (The filter must be nontrivial: along `⊥` every limit statement
holds.) -/
theorem not_continuousAt_of_tendsto_zero_of_tendsto_mul {X R : Type*} [TopologicalSpace X]
    [MulZeroClass R] [TopologicalSpace R] [ContinuousMul R] [T2Space R] {f g : X → R} {a : X}
    {l : Filter X} [l.NeBot] (hl : l ≤ 𝓝 a) (hg : Tendsto g l (𝓝 0)) {c : R} (hc : c ≠ 0)
    (h : Tendsto (fun x ↦ g x * f x) l (𝓝 c)) : ¬ ContinuousAt f a := by
  intro hf
  have h0 := hg.mul (hf.tendsto.mono_left hl)
  rw [zero_mul] at h0
  exact hc (tendsto_nhds_unique h h0)

/-- The pole criterion along punctured neighbourhoods of a non-isolated point: if `g` is
continuous at `a` with `g a = 0` and `g * f` tends to a nonzero limit along `𝓝[≠] a`, then `f` is
not continuous at `a`. (At an isolated point `𝓝[≠] a` is trivial, so the hypothesis holds
vacuously while every function is continuous; the instance `[(𝓝[≠] a).NeBot]` excludes this.) -/
theorem not_continuousAt_of_tendsto_mul_nhdsNE {X R : Type*} [TopologicalSpace X]
    [MulZeroClass R] [TopologicalSpace R] [ContinuousMul R] [T2Space R] {f g : X → R} {a : X}
    [(𝓝[≠] a).NeBot] (hg : ContinuousAt g a) (hga : g a = 0) {c : R} (hc : c ≠ 0)
    (h : Tendsto (fun x ↦ g x * f x) (𝓝[≠] a) (𝓝 c)) : ¬ ContinuousAt f a :=
  not_continuousAt_of_tendsto_zero_of_tendsto_mul nhdsWithin_le_nhds
    (hga ▸ hg.tendsto.mono_left nhdsWithin_le_nhds) hc h

end TauCeti

end
