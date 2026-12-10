/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Connected.Clopen

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Locally constant functions on a preconnected set

A function that is locally constant along a preconnected set takes the same value everywhere on
it. Mathlib's `IsLocallyConstant.apply_eq_of_preconnectedSpace` says this for a locally constant
function on a preconnected *space*; the statement below is the relative form, for a preconnected
subset `s` of an ambient space, with local constancy expressed by the `𝓝[s]` neighbourhood filter
rather than by passing to the subtype.

## Main declarations

* `IsPreconnected.apply_eq_of_eventually_eq`: a function whose value is locally constant along a
  preconnected set is constant along it.
* `Dense.rel_of_forall_mem_nhds`: on a preconnected space, a transitive relation that holds
  between the values of a function at the points of a dense set near every point holds between
  its values at any two points of the dense set.
* `TauCeti.apply_eq_of_forall_sub_lt`: a function on `[a, b] ⊆ ℝ` that agrees at the ends of every
  short subinterval agrees at `a` and `b`.

The example at the end of the file spells the statement out on the interval `[0, 1] ⊆ ℝ`, where it
says that a map into a discrete space continuous on `[0, 1]` cannot take two different values
there. That is the obstruction to extending a discrete-valued map off a closed subspace of a
space that is not totally disconnected.
-/

public section

open Filter Topology

namespace IsPreconnected

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- A function that is locally constant along a preconnected set is constant along it.

This is `IsLocallyConstant.apply_eq_of_preconnectedSpace` transported to the subspace `s`, and
the special case of `IsPreconnected.induction₂` for the relation `f y = f x`. -/
theorem apply_eq_of_eventually_eq {Y : Type*} {f : X → Y} (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, ∀ᶠ u in 𝓝[s] t, f u = f t) {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    f a = f b :=
  hs.induction₂ (fun x y => f y = f x) hf (fun _ _ _ _ _ _ hxy hyz => hyz.trans hxy)
    (fun _ _ _ _ => Eq.symm) hb ha

end IsPreconnected

namespace Dense

variable {X Y : Type*} [TopologicalSpace X] {S : Set X}

/-- **A relation that holds locally on a dense set holds globally on a preconnected space.** Let
`S` be dense in a preconnected space `X`, `r` a transitive relation and `f : X → Y`. Suppose that
every point of `X`, whether or not it lies in `S`, has a neighbourhood `W` such that
`r (f y) (f z)` for all `y, z ∈ S ∩ W`. Then `r (f a) (f b)` for all `a, b ∈ S`.

Typically `S` is a dense set of regular parameters, on which `f` is defined by a construction
that does not extend to the other parameters, and the hypothesis at a point outside `S` compares
the regular parameters on the two sides of an event. Density cannot be dropped: on `[0, 1]` with
`S = {0, 1}`, the hypothesis for equality holds near every point for every `f`. -/
theorem rel_of_forall_mem_nhds [PreconnectedSpace X] (hS : Dense S) {r : Y → Y → Prop}
    [IsTrans Y r] {f : X → Y} (h : ∀ x, ∃ W ∈ 𝓝 x, ∀ y ∈ S ∩ W, ∀ z ∈ S ∩ W, r (f y) (f z))
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : r (f a) (f b) := by
  choose W hW hr using h
  -- Points `x, x'` are related when `f` relates the points of `S` near `x` to those near `x'`.
  suffices H : ∀ x x', ∀ y ∈ S ∩ W x, ∀ z ∈ S ∩ W x', r (f y) (f z) from
    H a b a ⟨ha, mem_of_mem_nhds (hW a)⟩ b ⟨hb, mem_of_mem_nhds (hW b)⟩
  refine PreconnectedSpace.induction₂' _ (fun x ↦ ?_) ⟨fun x x' x'' h₁ h₂ y hy z hz ↦ ?_⟩
  · filter_upwards [eventually_mem_nhds_iff.2 (hW x)] with x' hx'
    -- Near `x`, the points of `S` near both `x` and `x'` link the two neighbourhoods.
    obtain ⟨w, hwS, hw, hw'⟩ := hS.inter_nhds_nonempty (inter_mem hx' (hW x'))
    exact ⟨fun y hy z hz ↦ _root_.trans (hr x y hy w ⟨hwS, hw⟩) (hr x' w ⟨hwS, hw'⟩ z hz),
      fun y hy z hz ↦ _root_.trans (hr x' y hy w ⟨hwS, hw'⟩) (hr x w ⟨hwS, hw⟩ z hz)⟩
  · obtain ⟨w, hw⟩ := hS.inter_nhds_nonempty (hW x')
    exact _root_.trans (h₁ y hy w hw) (h₂ w hw z hz)

end Dense

namespace TauCeti

/-- A function that takes the same value at the two ends of every subinterval of `[a, b] ⊆ ℝ` of
length less than a fixed `δ > 0` takes the same value at `a` and at `b`. This is the gluing step
for a quantity that is known to be unchanged across short subintervals. -/
theorem apply_eq_of_forall_sub_lt {Y : Type*} {f : ℝ → Y} {a b δ : ℝ} (hab : a ≤ b)
    (hδ : 0 < δ) (hf : ∀ ⦃p q⦄, a ≤ p → p ≤ q → q ≤ b → q - p < δ → f p = f q) : f a = f b := by
  refine isPreconnected_Icc.apply_eq_of_eventually_eq (fun t ht ↦ ?_) (Set.left_mem_Icc.2 hab)
    (Set.right_mem_Icc.2 hab)
  filter_upwards [inter_mem_nhdsWithin (Set.Icc a b) (Metric.ball_mem_nhds t hδ)]
    with s ⟨hs, hsδ⟩
  rw [Real.ball_eq_Ioo] at hsδ
  rcases le_total s t with h | h
  · exact hf hs.1 h ht.2 (by linarith [hsδ.1])
  · exact (hf ht.1 h hs.2 (by linarith [hsδ.2])).symm

end TauCeti

/-- On the preconnected set `[0, 1] ⊆ ℝ`, a map into a discrete space that is continuous there
takes the same value at `0` and at `1`; continuity on a discrete-valued map is local constancy. -/
example {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] {a b : Y} (hab : a ≠ b) :
    ¬ ∃ g : ℝ → Y, ContinuousOn g (Set.Icc 0 1) ∧ g 0 = a ∧ g 1 = b := by
  rintro ⟨g, hg, rfl, rfl⟩
  -- The singleton `{g t}` is open, so its preimage is a neighbourhood of `t` within `[0, 1]`.
  have h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝[Set.Icc (0 : ℝ) 1] t, g u = g t := fun t ht =>
    (hg t ht).preimage_mem_nhdsWithin ((isOpen_discrete {g t}).mem_nhds rfl)
  exact hab (isPreconnected_Icc.apply_eq_of_eventually_eq h (by norm_num) (by norm_num))
