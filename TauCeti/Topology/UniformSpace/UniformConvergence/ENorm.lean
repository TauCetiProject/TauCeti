/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import TauCeti.Topology.EMetricSpace.Basic

/-!
# Uniform convergence through suprema of extended distances and norms

A family of maps into a pseudo-extended-metric space converges uniformly on `s` exactly when the
supremum over `s` of the extended distances to the limit tends to zero
(`TauCeti.tendstoUniformlyOn_iff_tendsto_iSup_edist`). For maps into a seminormed group the extended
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
theorem TauCeti.tendstoUniformlyOn_iff_tendsto_iSup_edist {Y : Type*} [PseudoEMetricSpace Y]
    {f : ι → α → Y} {f₀ : α → Y} :
    TendstoUniformlyOn f f₀ l s ↔ Tendsto (fun i ↦ ⨆ x ∈ s, edist (f i x) (f₀ x)) l (𝓝 0) := by
  refine ⟨fun h ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, fun h ↦
    tendstoUniformlyOn_of_edist_le h <| .of_forall fun i ↦
      le_iSup₂ (f := fun x (_ : x ∈ s) ↦ edist (f i x) (f₀ x))⟩
  filter_upwards [EMetric.tendstoUniformlyOn_iff.1 h ε hε] with i hi
  exact iSup₂_le fun x hx ↦ (edist_comm _ _).trans_le (hi x hx).le

/-- Uniform convergence on `s` makes the supremum over `s` of the extended norm of the difference
tend to zero. -/
theorem TendstoUniformlyOn.tendsto_iSup_enorm_sub (h : TendstoUniformlyOn f f₀ l s) :
    Tendsto (fun i => ⨆ x ∈ s, ‖f i x - f₀ x‖ₑ) l (𝓝 0) := by
  simpa only [eDist_eq_eNorm_sub] using TauCeti.tendstoUniformlyOn_iff_tendsto_iSup_edist.1 h
