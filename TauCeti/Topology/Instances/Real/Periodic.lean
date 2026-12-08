/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bounds of continuous periodic functions on the real line

A family `f t x`, periodic in the real parameter `t` with a nonzero period and jointly continuous
in `(t, x)` with `x` in a compact space, is bounded
(`Function.Periodic.exists_bound_of_continuous_uncurry`). This is the parametrised version of
Mathlib's `Function.Periodic.isBounded_of_continuous`; time-periodic Hamiltonians on a compact
manifold are the basic example. Its unparametrised case is that a continuous periodic function
`f : ℝ → E` with nonzero period is bounded in norm (`Function.Periodic.exists_forall_norm_le`).

A continuous periodic function on the real line with nonzero period is moreover uniformly
continuous (`Function.Periodic.uniformContinuous_of_continuous`): it is uniformly continuous on a
compact window of three periods by the Heine–Cantor theorem, and shifting two close points by the
same multiple of the period moves them into that window.
-/

public section

open Set

namespace Function

/-- A family `f t x`, periodic in `t ∈ ℝ` with a nonzero period and jointly continuous in
`(t, x)` with `x` in a compact space, is bounded. -/
theorem Periodic.exists_bound_of_continuous_uncurry {X E : Type*} [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddGroup E] {f : ℝ → X → E} {c : ℝ} (hf : Periodic f c)
    (hc : c ≠ 0) (hcont : Continuous (uncurry f)) : ∃ B, ∀ t x, ‖f t x‖ ≤ B := by
  -- A positive period of `f`.
  have hf' : Periodic f |c| := by
    rcases abs_choice c with h | h <;> rw [h]
    exacts [hf, hf.neg]
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := |c|)).prod
    (isCompact_univ (X := X))).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, fun t x ↦ ?_⟩
  obtain ⟨t', ht', hft⟩ := hf'.exists_mem_Ico₀ (abs_pos.2 hc) t
  simpa only [hft, uncurry_apply_pair] using hB (t', x) ⟨Ico_subset_Icc_self ht', mem_univ x⟩

/-- A continuous periodic function `f : ℝ → E` with nonzero period, valued in a seminormed group,
is bounded in norm: there is a `B` with `‖f t‖ ≤ B` for all `t`. -/
theorem Periodic.exists_forall_norm_le {E : Type*} [SeminormedAddGroup E] {f : ℝ → E} {c : ℝ}
    (hp : Periodic f c) (hc : c ≠ 0) (hf : Continuous f) : ∃ B, ∀ t, ‖f t‖ ≤ B := by
  obtain ⟨B, hB⟩ := Periodic.exists_bound_of_continuous_uncurry (X := Unit)
    (f := fun t _ ↦ f t) (fun t ↦ funext fun _ ↦ hp t) hc (hf.comp continuous_fst)
  exact ⟨B, fun t ↦ hB t ()⟩

/-- A continuous periodic function `f : ℝ → α` with nonzero period, valued in a pseudometric
space, is uniformly continuous. -/
theorem Periodic.uniformContinuous_of_continuous {α : Type*} [PseudoMetricSpace α] {f : ℝ → α}
    {c : ℝ} (hp : Periodic f c) (hc : c ≠ 0) (hf : Continuous f) : UniformContinuous f := by
  -- A positive period of `f`.
  have hp' : Periodic f |c| := by
    rcases abs_choice c with h | h <;> rw [h]
    exacts [hp, hp.neg]
  have hc' : 0 < |c| := abs_pos.2 hc
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -|c|) (b := 2 * |c|)).uniformContinuousOn_of_continuous
      hf.continuousOn) ε hε
  refine ⟨min δ |c|, lt_min hδ hc', fun {x y} hxy ↦ ?_⟩
  -- Shift `x` into `[0, |c|)` and `y` by the same multiple of `|c|`.
  set k := toIcoDiv hc' 0 x
  have hx := toIcoMod_mem_Ico hc' 0 x
  rw [← self_sub_toIcoDiv_zsmul, zero_add] at hx
  rw [Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hxy
  rw [← hp'.sub_zsmul_eq k (x := x), ← hp'.sub_zsmul_eq k (x := y)]
  refine hδf _ ⟨by linarith [hx.1], by linarith [hx.2]⟩ _
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ?_
  rw [Real.dist_eq, sub_sub_sub_cancel_right, abs_lt]
  constructor <;> linarith [hx.1, hx.2]

end Function
