/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Pointwise compactness of sets of Lipschitz functions

The `K`-Lipschitz maps from a pseudometric space to a proper metric space which send a given point
into a given compact set form a compact set for the topology of pointwise convergence. No
compactness of the source is needed. With real values this gives, for any pseudometric space, a
compact space of test functions with a common Lipschitz constant.

## Main results

* `IsCompact.setOf_lipschitzWith_apply_mem`: the compactness of this set in the product `X → Y`.
-/

public section

open Metric Set
open scoped NNReal

/-- For a compact subset `s` of a proper metric space `Y`, the `K`-Lipschitz maps `X → Y` sending
`x₀` into `s` form a compact set for the topology of pointwise convergence. -/
theorem IsCompact.setOf_lipschitzWith_apply_mem {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    [ProperSpace Y] {s : Set Y} (hs : IsCompact s) (K : ℝ≥0) (x₀ : X) :
    IsCompact {f : X → Y | LipschitzWith K f ∧ f x₀ ∈ s} := by
  refine (isCompact_univ_pi fun x ↦ hs.cthickening (r := K * dist x x₀)).of_isClosed_subset
    ((isClosed_setOfPred_lipschitzWith K).inter (hs.isClosed.preimage (continuous_apply x₀))) ?_
  rintro f ⟨hf, h₀⟩ x -
  exact mem_cthickening_of_dist_le _ _ _ _ h₀ (hf.dist_le_mul x x₀)
