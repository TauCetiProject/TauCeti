/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Topology.Order.DecreasingRearrangement.Basic

/-!
# Measurability of the decreasing rearrangement

For a countable index type `ι`, each term `TauCeti.decreasingRearrangement r n` of the decreasing
rearrangement is a measurable function of the family `r : ι → ℝ`, for the product σ-algebra. At a
nonnegative threshold `a`, the term exceeds `a` exactly when the family is bounded above and
`n + 1` distinct entries exceed `a` (`TauCeti.lt_decreasingRearrangement_iff`): this is a countable
union, over the finite sets of indices, of finite intersections of coordinate tests. This lets
ranked sequences of countably many random sizes, such as the frequencies of the blocks of a random
partition, be treated as random variables.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {ι : Type*} [Countable ι]

/-- **Measurability of the rearrangement.** For countably many indices, each term of the
decreasing rearrangement is a measurable function of the family. -/
@[fun_prop]
theorem measurable_decreasingRearrangement (n : ℕ) :
    Measurable fun r : ι → ℝ ↦ decreasingRearrangement r n := by
  refine measurable_of_Ioi fun a ↦ ?_
  rcases lt_or_ge a 0 with ha | ha
  · -- Every term is nonnegative, so it exceeds a negative threshold.
    convert MeasurableSet.univ
    exact eq_univ_of_forall fun r ↦ ha.trans_le (decreasingRearrangement_nonneg n)
  -- At a nonnegative threshold the term vanishes off the families bounded above, and on them
  -- it is tested by `n + 1` entries.
  have hB : MeasurableSet {r : ι → ℝ | BddAbove (range r)} :=
    measurableSet_bddAbove_range (f := fun i (r : ι → ℝ) ↦ r i) measurable_pi_apply
  have hU : MeasurableSet {r : ι → ℝ | ∃ s : Finset ι, s.card = n + 1 ∧ ∀ i ∈ s, a < r i} := by
    simp only [ofPred_exists]
    refine .iUnion fun s ↦ ?_
    by_cases hs : s.card = n + 1
    · have h : {r : ι → ℝ | s.card = n + 1 ∧ ∀ i ∈ s, a < r i} = ⋂ i ∈ s, {r | a < r i} := by
        ext r
        simp [hs]
      rw [h]
      exact Finset.measurableSet_biInter s fun i _ ↦
        measurableSet_lt measurable_const (measurable_pi_apply i)
    · simp [hs]
  convert hB.inter hU using 1
  ext r
  by_cases hr : BddAbove (range r)
  · simp [hr, lt_decreasingRearrangement_iff hr ha]
  · simp [hr, ha.not_gt]

end TauCeti
