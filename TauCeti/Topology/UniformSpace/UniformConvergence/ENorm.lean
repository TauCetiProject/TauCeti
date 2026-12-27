/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.ENorm
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Uniform convergence through the supremum of the extended norm

A family of maps into a seminormed group converges uniformly on `s` exactly when the supremum
over `s` of the extended norm of the difference tends to zero. This file records the forward
direction, the form in which uniform convergence enters bounds on lower Lebesgue integrals. The
supremum over `s` of the extended norm of the maps then converges to that of the limit.
-/

public section

open Filter
open scoped ENNReal Topology

variable {ι α X : Type*} [SeminormedAddCommGroup X] {l : Filter ι} {f : ι → α → X} {f₀ : α → X}
  {s : Set α}

/-- Uniform convergence on `s` makes the supremum over `s` of the extended norm of the difference
tend to zero. -/
theorem TendstoUniformlyOn.tendsto_iSup_enorm_sub (h : TendstoUniformlyOn f f₀ l s) :
    Tendsto (fun i => ⨆ x ∈ s, ‖f i x - f₀ x‖ₑ) l (𝓝 0) := by
  simpa only [eDist_eq_eNorm_sub] using TauCeti.tendstoUniformlyOn_iff_tendsto_iSup_edist.1 h

/-- Uniform convergence on `s` makes the supremum over `s` of the extended norm of the maps tend to
the supremum of the extended norm of the limit. -/
theorem TendstoUniformlyOn.tendsto_iSup_eNorm (h : TendstoUniformlyOn f f₀ l s) :
    Tendsto (fun i ↦ ⨆ x ∈ s, ‖f i x‖ₑ) l (𝓝 (⨆ x ∈ s, ‖f₀ x‖ₑ)) := by
  have hd := h.tendsto_iSup_enorm_sub
  simp only [iSup_subtype'] at hd ⊢
  exact TauCeti.tendsto_iSup_eNorm_of_tendsto_iSup_eNorm_sub hd
