/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.SetConvergence

/-!
# Hausdorff convergence of decreasing families of compact sets

In an extended metric space a decreasing family of compact sets converges to its intersection
in the Hausdorff extended distance (`Antitone.tendsto_hausdorffEDist_iInter`). In metric spaces,
`Antitone.tendsto_hausdorffDist_iInter` gives the corresponding real-valued limit.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Antitone

variable {X ι : Type*} [Preorder ι] {K : ι → Set X}

/-- A decreasing family of compact sets in an extended metric space converges to its intersection
in the Hausdorff extended distance, even when the intersection is empty. -/
theorem tendsto_hausdorffEDist_iInter [EMetricSpace X] (hK : Antitone K)
    (hc : ∀ i, IsCompact (K i)) :
    Tendsto (fun i ↦ hausdorffEDist (K i) (⋂ j, K j)) atTop (𝓝 0) := by
  rcases (atTop : Filter ι).eq_or_neBot with h | h
  · simp [h]
  obtain ⟨⟨i⟩, _⟩ := atTop_neBot_iff.1 h
  have hlim := hK.isKuratowskiLimit_iInter_closure
  simp only [fun j ↦ (hc j).isClosed.closure_eq] at hlim
  exact hlim.tendsto_hausdorffEDist (hc i) ((eventually_ge_atTop i).mono fun _ hj ↦ hK hj)

/-- A decreasing family of compact sets in a metric space converges to its intersection in
the Hausdorff distance. -/
theorem tendsto_hausdorffDist_iInter [MetricSpace X] (hK : Antitone K)
    (hc : ∀ i, IsCompact (K i)) :
    Tendsto (fun i ↦ hausdorffDist (K i) (⋂ j, K j)) atTop (𝓝 0) := by
  simpa only [hausdorffDist, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hK.tendsto_hausdorffEDist_iInter hc)

end Antitone
