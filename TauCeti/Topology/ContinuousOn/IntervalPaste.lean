/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith

/-!
# Pasting continuous paths on adjacent real intervals
-/

public section

open Set

namespace TauCeti

/-- Paste a path on a closed interval to a translated path with the same endpoint. -/
theorem continuousOn_piecewise_Iic_add {F : Type*} [TopologicalSpace F] {u v : ℝ → F} {τ T : ℝ}
    (hu : ContinuousOn u (Icc 0 τ)) (hv : ContinuousOn v (Icc 0 T)) (h : v 0 = u τ) :
    ContinuousOn ((Iic τ).piecewise u (fun t ↦ v (t - τ))) (Icc 0 (τ + T)) := by
  apply ContinuousOn.piecewise
  · intro a ha
    rw [frontier_Iic] at ha
    have he : a = τ := ha.2
    simpa [he] using h.symm
  · rw [isClosed_Iic.closure_eq]
    exact hu.mono fun t ht ↦ ⟨ht.1.1, ht.2⟩
  · apply hv.comp (by fun_prop)
    intro t ht
    have hh := ht.2
    rw [compl_Iic, closure_Ioi] at hh
    exact ⟨sub_nonneg.mpr hh, by linarith [ht.1.2]⟩

end TauCeti
