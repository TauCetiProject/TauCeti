/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Order.LeftStep
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.Topology.Order.Cadlag

/-!
# Regularity in time of the sums along a finite set

Let `s` be a finite set of times, `x` a path and `φ` a function of two points of the space which is
continuous in its second argument and vanishes on the diagonal, for instance the squared distance.
The sum of the terms `φ (x d⁻) (x d)` over the points `d` of the partition of `[⊥, t]` cut out by
`s`, where `d⁻` is the previous point, is a function of `t`. This file shows that it inherits the
regularity of the path:

* `IsCadlag.sum_leftStep`: it is càdlàg if the path is càdlàg;
* `Filter.Tendsto.sum_leftStep`: if the path has the left value `x'` at `t`, then so does the sum,
  and its left value is obtained by replacing `x t` by `x'` in the last term.

As elsewhere, the left value of a path at `t` is its limit along `atTop` on `Iio t`: the left limit
if `t` is not isolated on the left, and the value at the predecessor of `t` when there is one.
-/

public section

open Filter Set
open scoped Topology

variable {ι E M : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace E] [AddCommMonoid M]
  [TopologicalSpace M] [ContinuousAdd M] {φ : E → E → M} {x : ι → E}

/-- For a function `φ` of two points which is continuous in its second argument and vanishes on the
diagonal, the sum of `φ` over the consecutive values of a càdlàg path along the partition of
`[⊥, t]` cut out by a finite set is a càdlàg function of `t`. -/
theorem IsCadlag.sum_leftStep [TopologicalSpace ι] [OrderClosedTopology ι] (hx : IsCadlag x)
    (hφ : ∀ a, Continuous (φ a)) (hφ₀ : ∀ a, φ a a = 0) (s : Finset ι) :
    IsCadlag fun t ↦ ∑ d ∈ insert t (s.filter (· < t)), φ (x (s.leftStep d)) (x d) := by
  induction s using Finset.induction_on_max with
  | empty => simpa [Function.comp_def] using hx.continuous_comp (hφ (x ⊥))
  | insert m s hs ih =>
    simp only [Finset.sum_insert_leftStep_insert_of_forall_lt (φ := fun a b ↦ φ (x a) (x b)) hs
      fun _ ↦ hφ₀ _]
    -- The last term only depends on the path after time `m`.
    have h (t : ι) : φ (x (min t m)) (x t) = φ (x m) (x (max t m)) := by
      rcases le_total t m with htm | hmt
      · rw [min_eq_left htm, max_eq_right htm, hφ₀, hφ₀]
      · rw [min_eq_right hmt, max_eq_left hmt]
    simp only [h]
    exact (ih.comp_min_const m).continuous_comp₂
      ((hx.comp_monotone (monotone_id.max monotone_const)
        (continuous_id.max continuous_const)).continuous_comp (hφ (x m))) continuous_add

/-- For a function `φ` of two points which is continuous in its second argument and vanishes on the
diagonal, consider the sum of `φ` over the consecutive values of a path along the partition of
`[⊥, t]` cut out by a finite set. If the path has the left value `x'` at `t`, then the left value of
the sum is obtained by replacing the value of the path at `t` by `x'` in the last term. -/
theorem Filter.Tendsto.sum_leftStep {t : ι} {x' : E}
    (hx : Tendsto (fun r : Iio t ↦ x r) atTop (𝓝 x')) (hφ : ∀ a, Continuous (φ a))
    (hφ₀ : ∀ a, φ a a = 0) (s : Finset ι) :
    Tendsto (fun r : Iio t ↦
        ∑ d ∈ insert (r : ι) (s.filter (· < (r : ι))), φ (x (s.leftStep d)) (x d)) atTop
      (𝓝 (∑ d ∈ s.filter (· < t), φ (x (s.leftStep d)) (x d) + φ (x (s.leftStep t)) x')) := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · have : IsEmpty (Iio (⊥ : ι)) := ⟨fun r ↦ not_lt_bot r.property⟩
    simp [filter_eq_bot_of_isEmpty]
  have hlim : Tendsto (fun r : Iio t ↦ φ (x (s.leftStep t)) (x r)) atTop
      (𝓝 (φ (x (s.leftStep t)) x')) :=
    ((hφ (x (s.leftStep t))).tendsto x').comp hx
  refine (tendsto_const_nhds.add hlim).congr' ?_
  filter_upwards [eventually_ge_atTop (⟨s.leftStep t, Finset.leftStep_lt ht⟩ : Iio t)] with r hr
  exact (Finset.sum_insert_leftStep_of_leftStep_le (φ := fun a b ↦ φ (x a) (x b)) hr r.property.le
    fun _ ↦ hφ₀ _).symm
