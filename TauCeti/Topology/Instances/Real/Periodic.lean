/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Bounds and uniform continuity of continuous periodic functions on the real line

A family `f t x`, periodic in the real parameter `t` with a nonzero period and jointly continuous
in `(t, x)` with `x` in a compact space, is bounded
(`Function.Periodic.exists_bound_of_continuous_uncurry`). This is the parametrised version of
Mathlib's `Function.Periodic.isBounded_of_continuous`; time-periodic Hamiltonians on a compact
manifold are the basic example. Its unparametrised case is that a continuous periodic function
`f : ℝ → E` with nonzero period is bounded in norm (`Function.Periodic.exists_forall_norm_le`).

A continuous periodic function on the real line with nonzero period, valued in a uniform space,
is moreover uniformly continuous (`Function.Periodic.uniformContinuous_of_continuous`). For
instance, the Riemann sums of a continuous function of period one converge uniformly to its
integral over a period.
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

/-- A continuous periodic function `f : ℝ → α` with nonzero period, valued in a uniform space, is
uniformly continuous. -/
theorem Periodic.uniformContinuous_of_continuous {α : Type*} [UniformSpace α] {f : ℝ → α}
    {c : ℝ} (hp : Periodic f c) (hc : c ≠ 0) (hf : Continuous f) : UniformContinuous f := by
  -- A positive period of `f`.
  have hp' : Periodic f |c| := by
    rcases abs_choice c with h | h <;> rw [h]
    exacts [hp, hp.neg]
  have : Fact (0 < |c|) := ⟨abs_pos.2 hc⟩
  -- `f` factors through the compact circle `AddCircle |c|`, where it is uniformly continuous by
  -- the Heine–Cantor theorem, and the covering map `ℝ → AddCircle |c|` is uniformly continuous.
  have hl : Continuous hp'.lift :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples |c|)).continuous_iff.2 hf
  have hmk : UniformContinuous ((↑) : ℝ → AddCircle |c|) :=
    uniformContinuous_of_continuousAt_zero (QuotientAddGroup.mk' (AddSubgroup.zmultiples |c|))
      continuous_quot_mk.continuousAt
  exact funext hp'.lift_coe ▸ (CompactSpace.uniformContinuous_of_continuous hl).comp hmk

end Function
