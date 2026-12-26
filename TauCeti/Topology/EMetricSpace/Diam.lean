/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Diam

/-!
# Extended diameters of products

The product of two extended pseudometric spaces carries the maximum distance, so the diameter of
`s ×ˢ t` is at most the larger of the diameters of `s` and `t`, with equality when both sets are
nonempty. If one factor is empty then so is the product, whatever the diameter of the other factor.

## Main results

* `Metric.ediam_prod_le`: `ediam (s ×ˢ t) ≤ max (ediam s) (ediam t)`.
* `Metric.ediam_prod`: equality for nonempty `s` and `t`.
-/

public section

namespace Metric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The extended diameter of a product set, for the maximum distance, is at most the larger of the
extended diameters of the factors. -/
theorem ediam_prod_le (s : Set X) (t : Set Y) : ediam (s ×ˢ t) ≤ max (ediam s) (ediam t) :=
  ediam_le fun _ hp _ hq ↦
    max_le_max (edist_le_ediam_of_mem hp.1 hq.1) (edist_le_ediam_of_mem hp.2 hq.2)

/-- The extended diameter of a product of nonempty sets, for the maximum distance, is the larger of
the extended diameters of the factors. -/
theorem ediam_prod {s : Set X} {t : Set Y} (hs : s.Nonempty) (ht : t.Nonempty) :
    ediam (s ×ˢ t) = max (ediam s) (ediam t) := by
  obtain ⟨x₀, hx₀⟩ := hs
  obtain ⟨y₀, hy₀⟩ := ht
  refine le_antisymm (ediam_prod_le s t) (max_le (ediam_le fun x hx x' hx' ↦ ?_)
    (ediam_le fun y hy y' hy' ↦ ?_))
  · exact (le_max_left _ _).trans
      (edist_le_ediam_of_mem (Set.mk_mem_prod hx hy₀) (Set.mk_mem_prod hx' hy₀))
  · exact (le_max_right _ _).trans
      (edist_le_ediam_of_mem (Set.mk_mem_prod hx₀ hy) (Set.mk_mem_prod hx₀ hy'))

end Metric
