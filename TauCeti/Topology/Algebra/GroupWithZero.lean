/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# Continuous functions into topological groups with zero

Criteria for a pole, the quotient of two continuous functions vanishing nowhere, and zero as a limit
of units.

* `TauCeti.not_continuousAt_of_tendsto_zero_of_tendsto_mul`: the pole criterion: a function `f`
  for which a factor `g` tending to `0` makes `g * f` tend to a nonzero limit along a nontrivial
  filter `l ≤ 𝓝 a` is not continuous at `a`. This needs only a Hausdorff multiplication with
  continuous product and an absorbing zero.
* `TauCeti.not_continuousAt_of_tendsto_mul_nhdsNE`: the criterion along the punctured
  neighbourhoods of a non-isolated point `a` (at an isolated point the punctured filter is trivial,
  the limit hypothesis holds vacuously, and every function is continuous).
* `ContinuousOn.exists_continuousOn_eq_mul_of_ne_zero`: two functions continuous on a set and
  vanishing nowhere on it differ there by a continuous factor vanishing nowhere.
* `Units.zero_mem_closure_range_val`: `0` is a limit of units if it is not isolated.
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

/-- Two functions continuous on `s` and vanishing nowhere on `s`, with values in a topological group
with zero, differ on `s` by a continuous factor vanishing nowhere, their quotient. -/
theorem _root_.ContinuousOn.exists_continuousOn_eq_mul_of_ne_zero {G₀ : Type*} [GroupWithZero G₀]
    [TopologicalSpace G₀] [ContinuousInv₀ G₀] [ContinuousMul G₀] {B : Type*} [TopologicalSpace B]
    {s : Set B} {f g : B → G₀} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hf0 : ∀ b ∈ s, f b ≠ 0) (hg0 : ∀ b ∈ s, g b ≠ 0) :
    ∃ u : B → G₀, ContinuousOn u s ∧ ∀ b ∈ s, u b ≠ 0 ∧ g b = u b * f b :=
  ⟨fun b ↦ g b / f b, hg.div hf hf0, fun b hb ↦
    ⟨div_ne_zero (hg0 b hb) (hf0 b hb), (div_mul_cancel₀ _ (hf0 b hb)).symm⟩⟩

/-- In a group with zero whose topology does not isolate `0`, for instance a nontrivially normed
field, `0` is a limit of units. -/
theorem _root_.Units.zero_mem_closure_range_val {G₀ : Type*} [GroupWithZero G₀]
    [TopologicalSpace G₀] [(𝓝[≠] (0 : G₀)).NeBot] :
    (0 : G₀) ∈ closure (Set.range ((↑) : G₀ˣ → G₀)) := by
  rw [Units.range_val_eq_compl_zero]
  exact dense_compl_singleton 0 0

end TauCeti
