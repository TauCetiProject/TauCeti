/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Extended diameters of bounded families and compact sets, and totally bounded families

A family at distance at most `R ≠ ⊤` from a point has range of finite diameter. The range of a
family is totally bounded exactly when, for every `ε > 0`, finitely many members of the family are
such that every member is at distance less than `ε` from one of them.

## Main results

* `TauCeti.ediam_range_ne_top_of_edist_le`: the range of such a family has finite diameter.
* `IsCompact.exists_mem_ediam_eq_edist`: a nonempty compact set attains its extended diameter.
* `EMetric.totallyBounded_range_iff`: total boundedness of the range of a family.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [PseudoEMetricSpace X] {x : X}

/-- A family at distance at most `R ≠ ⊤` from a point has range of finite diameter. -/
theorem ediam_range_ne_top_of_edist_le {ι : Type*} {R : ℝ≥0∞} (hR : R ≠ ⊤) {w : ι → X}
    (hw : ∀ i, edist x (w i) ≤ R) : Metric.ediam (range w) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := 2 * R) (by finiteness)
    ((Metric.ediam_mono (t := Metric.closedEBall x R) ?_).trans Metric.ediam_closedEBall_le)
  rintro _ ⟨i, rfl⟩
  exact Metric.mem_closedEBall.2 (by rw [edist_comm]; exact hw i)

end TauCeti

/-- A nonempty compact set in a pseudoemetric space attains its extended diameter. -/
theorem IsCompact.exists_mem_ediam_eq_edist {X : Type*} [PseudoEMetricSpace X] {s : Set X}
    (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ x ∈ s, ∃ y ∈ s, Metric.ediam s = edist x y := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ :=
    (hs.prod hs).exists_isMaxOn (hne.prod hne) continuous_edist.continuousOn
  refine ⟨x, hx, y, hy, le_antisymm ?_ (Metric.edist_le_ediam_of_mem hx hy)⟩
  exact Metric.ediam_le fun u hu v hv ↦ @hmax (u, v) ⟨hu, hv⟩

/-- The range of a family in a pseudoemetric space is totally bounded exactly when, for every
`ε > 0`, finitely many members of the family are such that every member is at distance less than `ε`
from one of them. -/
theorem EMetric.totallyBounded_range_iff {X ι : Type*} [PseudoEMetricSpace X] {f : ι → X} :
    TotallyBounded (range f) ↔
      ∀ ε > 0, ∃ t : Set ι, t.Finite ∧ ∀ i, ∃ j ∈ t, edist (f i) (f j) < ε := by
  simp only [EMetric.totallyBounded_iff', ← image_univ, exists_subset_image_finite_and]
  simp [subset_def]
