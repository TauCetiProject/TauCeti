/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.MaxDiv
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Clipped logarithmic envelopes for functions vanishing at infinity

For `f : C₀(α, E)` and `δ > 0`, the clipped logarithmic envelope `TauCeti.logMaxDiv f δ` has
compact support (`ZeroAtInftyContinuousMap.hasCompactSupport_logMaxDiv`).
-/

public section

open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {α E : Type*} [TopologicalSpace α] [SeminormedAddCommGroup E]

/-- For `δ > 0` and `f : C₀(α, E)`, `TauCeti.logMaxDiv f δ` has compact support because
`‖f x‖ < δ` outside a compact set, so the closed superlevel set `{x | δ ≤ ‖f x‖}` is compact. -/
theorem hasCompactSupport_logMaxDiv (f : C₀(α, E)) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (TauCeti.logMaxDiv f δ) := by
  obtain ⟨K, hK, hKlt⟩ := f.exists_isCompact_norm_lt hδ
  have hclosed : IsClosed {x : α | δ ≤ ‖f x‖} :=
    isClosed_le continuous_const (map_continuous f).norm
  have hsub : Function.support (TauCeti.logMaxDiv f δ) ⊆ {x : α | δ ≤ ‖f x‖} := fun x hx ↦
    not_le.1 (fun hle ↦ hx ((TauCeti.logMaxDiv_eq_zero_iff f hδ x).2 hle)) |>.le
  exact hK.of_isClosed_subset isClosed_closure
    ((closure_minimal hsub hclosed).trans fun x hx ↦ by_contra fun hxK ↦ (hKlt x hxK).not_ge hx)

end ZeroAtInftyContinuousMap
