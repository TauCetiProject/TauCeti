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

/-!
# Regularity in time of the sums along a finite set

Let `s` be a finite set of times, `x` a path and `φ` a function of two points of the space which is
continuous in its second argument and vanishes on the diagonal, for instance the squared distance.
The sum of the terms `φ (x d⁻) (x d)` over the points `d` of the partition of `[⊥, t]` cut out by
`s`, where `d⁻` is the previous point, is a function of `t`. This file shows that it inherits the
regularity of the path:

* `IsRightContinuous.sum_leftStep`: it is right-continuous if the path is right-continuous;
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
diagonal, the sum of `φ` over the consecutive values of a right-continuous path along the partition
of `[⊥, t]` cut out by a finite set is a right-continuous function of `t`. -/
theorem IsRightContinuous.sum_leftStep [TopologicalSpace ι] [ClosedIciTopology ι]
    (hx : IsRightContinuous x) (hφ : ∀ a, Continuous (φ a)) (hφ₀ : ∀ a, φ a a = 0) (s : Finset ι) :
    IsRightContinuous fun t ↦ ∑ d ∈ insert t (s.filter (· < t)), φ (x (s.leftStep d)) (x d) := by
  intro t
  rcases (𝓝[>] t).eq_or_neBot with h | h
  · simp [ContinuousWithinAt, h]
  -- Just after `t`, the points of `s` before the current time are those up to `t`.
  have hfilter : ∀ᶠ u in 𝓝[>] t, s.filter (· < u) = s.filter (· ≤ t) := by
    have hs : ∀ᶠ u in 𝓝[>] t, ∀ d ∈ s, t < d → u < d := (Finset.eventually_all s).2 fun d _ ↦
      eventually_imp_distrib_left.2 fun htd ↦
        eventually_of_mem (Ioo_mem_nhdsGT htd) fun _ hu ↦ hu.2
    filter_upwards [hs, self_mem_nhdsWithin] with u hu htu
    exact Finset.filter_congr fun d hd ↦
      ⟨fun hdu ↦ not_lt.1 fun htd ↦ (hu d hd htd).not_gt hdu, fun hdt ↦ hdt.trans_lt htu⟩
  obtain ⟨v, hv, htv⟩ := (hfilter.and self_mem_nhdsWithin).exists
  have hstep : s.leftStep v ≤ t := by
    rw [Finset.leftStep_def, hv]
    exact Finset.sup_le fun d hd ↦ (Finset.mem_filter.1 hd).2
  rw [ContinuousWithinAt, Finset.sum_insert_leftStep_of_leftStep_le
    (φ := fun a b ↦ φ (x a) (x b)) hstep htv.le fun _ ↦ hφ₀ _]
  refine (tendsto_const_nhds.add (((hφ (x (s.leftStep v))).tendsto _).comp (hx t))).congr' ?_
  filter_upwards [hfilter, self_mem_nhdsWithin] with u hu _
  have hstepu : s.leftStep u = s.leftStep v := by
    rw [Finset.leftStep_def, Finset.leftStep_def, hu, hv]
  rw [Finset.sum_insert (by simp), add_comm, hstepu, hu, hv, Function.comp_apply]

/-- For a function `φ` of two points which is continuous in its second argument and vanishes on the
diagonal, the sum of `φ` over the consecutive values of a càdlàg path along the partition of
`[⊥, t]` cut out by a finite set is a càdlàg function of `t`. -/
theorem IsCadlag.sum_leftStep [TopologicalSpace ι] [OrderClosedTopology ι] (hx : IsCadlag x)
    (hφ : ∀ a, Continuous (φ a)) (hφ₀ : ∀ a, φ a a = 0) (s : Finset ι) :
    IsCadlag fun t ↦ ∑ d ∈ insert t (s.filter (· < t)), φ (x (s.leftStep d)) (x d) := by
  refine ⟨hx.isRightContinuous.sum_leftStep hφ hφ₀ s, fun t ↦ ?_⟩
  rcases eq_or_ne t ⊥ with rfl | ht
  · exact ⟨0, by simp⟩
  obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
  -- Just before `t`, only the last term of the sum depends on the time.
  refine ⟨∑ d ∈ s.filter (· < t), φ (x (s.leftStep d)) (x d) + φ (x (s.leftStep t)) l, ?_⟩
  refine (tendsto_const_nhds.add (((hφ (x (s.leftStep t))).tendsto l).comp hl)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (Finset.leftStep_lt ht)] with u hu
  exact (Finset.sum_insert_leftStep_of_leftStep_le (φ := fun a b ↦ φ (x a) (x b)) hu.1.le hu.2.le
    fun _ ↦ hφ₀ _).symm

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
