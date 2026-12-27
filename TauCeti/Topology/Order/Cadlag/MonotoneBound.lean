/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Monotone

/-!
# Càdlàg functions from bounds on their increments

A function `f` with values in a complete metric space is càdlàg as soon as its increments are
controlled by those of a right-continuous real function `g`, in the sense that
`dist (f p) (f q) ^ 2 ≤ g q - g p` for `p ≤ q`; such a `g` is monotone. The function `f` need not
have bounded variation: the squares are what appears for a Hilbert-valued path `x` with orthogonal
increments on an index with a least element, for which `g t` can be taken to be `‖x t - x ⊥‖ ^ 2`,
the squared norm of the increment from the initial time, when it is right-continuous.

## Main statements

* `TauCeti.isCadlag_of_dist_sq_le`: the criterion in a complete metric space.
* `TauCeti.isCadlag_of_norm_sub_sq_le`: the criterion in a Banach space.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] {g : ι → ℝ}

/-- A function into a complete metric space with `dist (f p) (f q) ^ 2 ≤ g q - g p` for `p ≤ q`,
where `g` is right-continuous, is càdlàg. -/
theorem isCadlag_of_dist_sq_le [OrderTopology ι] {E : Type*} [PseudoMetricSpace E]
    [CompleteSpace E] {f : ι → E} (hg_right : IsRightContinuous g)
    (hfg : ∀ p q, p ≤ q → dist (f p) (f q) ^ 2 ≤ g q - g p) : IsCadlag f where
  isRightContinuous t := by
    have h : Tendsto (fun s ↦ √(g s - g t)) (𝓝[>] t) (𝓝 0) := by
      simpa using ((hg_right t).tendsto.sub_const (g t)).sqrt
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ h)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [dist_comm]
    exact Real.le_sqrt_of_sq_le (hfg t s (le_of_lt hs))
  tendsto_nhdsLT t := by
    rcases (𝓝[<] t).eq_or_neBot with h | h
    · exact ⟨f t, by simp [h]⟩
    have hg : Monotone g := fun p q hpq ↦ sub_nonneg.1 ((sq_nonneg _).trans (hfg p q hpq))
    -- `g` has a left limit at `t`, so `f` satisfies the Cauchy criterion there
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    have hg_cauchy := (hg.tendsto_nhdsLT t).cauchy_map
    obtain ⟨s, hs, hsε⟩ := (Metric.cauchy_iff.1 hg_cauchy).2 (ε ^ 2) (by positivity)
    refine ⟨f '' (g ⁻¹' s), image_mem_map hs, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    wlog hpq : p ≤ q generalizing p q
    · rw [dist_comm]
      exact this q hq p hp (le_of_not_ge hpq)
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hfg p q hpq).trans_lt ?_)
    have h := hsε _ hq _ hp
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans_lt h

/-- A function into a Banach space with `‖f q - f p‖ ^ 2 ≤ g q - g p` for `p ≤ q`, where `g` is
right-continuous, is càdlàg. -/
theorem isCadlag_of_norm_sub_sq_le [OrderTopology ι] {E : Type*} [SeminormedAddCommGroup E]
    [CompleteSpace E] {f : ι → E} (hg_right : IsRightContinuous g)
    (hfg : ∀ p q, p ≤ q → ‖f q - f p‖ ^ 2 ≤ g q - g p) : IsCadlag f :=
  isCadlag_of_dist_sq_le hg_right fun p q hpq ↦ by
    rw [dist_eq_norm, norm_sub_rev]
    exact hfg p q hpq

end TauCeti
