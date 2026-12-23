/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Uniform convergence through suprema of extended distances and norms

A family of maps into a pseudo-extended-metric space converges uniformly on `s` exactly when the
supremum over `s` of the extended distances to the limit tends to zero
(`tendstoUniformlyOn_iff_tendsto_iSup_edist`). For maps into a seminormed group the extended
distance is the extended norm of the difference. This file records the forward direction in that
case, the form in which uniform convergence enters bounds on lower Lebesgue integrals.
-/

public section

open Filter
open scoped ENNReal Topology

variable {ι α X : Type*} [SeminormedAddCommGroup X] {l : Filter ι} {f : ι → α → X} {f₀ : α → X}
  {s : Set α}

/-- Uniform convergence on `s` means that the supremum over `s` of the extended distances to the
limit tends to zero. For `s = ∅` both sides hold. -/
theorem tendstoUniformlyOn_iff_tendsto_iSup_edist {Y : Type*} [PseudoEMetricSpace Y]
    {f : ι → α → Y} {f₀ : α → Y} :
    TendstoUniformlyOn f f₀ l s ↔ Tendsto (fun i ↦ ⨆ x ∈ s, edist (f i x) (f₀ x)) l (𝓝 0) := by
  rw [EMetric.tendstoUniformlyOn_iff]
  refine ⟨fun h ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h ε hε] with i hi
    exact iSup₂_le fun x hx ↦ (edist_comm _ _).trans_le (hi x hx).le
  · filter_upwards [h.eventually_lt_const hε] with i hi x hx
    exact (edist_comm _ _).trans_lt <|
      (le_iSup₂ (f := fun x (_ : x ∈ s) ↦ edist (f i x) (f₀ x)) x hx).trans_lt hi

/-- Uniform convergence on `s` makes the supremum over `s` of the extended norm of the difference
tend to zero. -/
theorem TendstoUniformlyOn.tendsto_iSup_enorm_sub (h : TendstoUniformlyOn f f₀ l s) :
    Tendsto (fun i => ⨆ x ∈ s, ‖f i x - f₀ x‖ₑ) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  filter_upwards [EMetric.tendstoUniformlyOn_iff.1 h ε hε] with i hi
  refine iSup₂_le fun x hx => ?_
  rw [← eDist_eq_eNorm_sub, edist_comm]
  exact (hi x hx).le
