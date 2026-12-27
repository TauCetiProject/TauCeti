/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Topology.EMetricSpace.Defs

/-!
# Weighted sum distance on a finite product

The weighted sum of coordinate distances gives an extended pseudometric even when some
weights vanish. Use `pseudoEMetricSpaceWeightedPi` locally to work with this distance in
place of the usual supremum distance, for example when measuring transportation costs.
-/

public section

open scoped NNReal ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)]

/-- The extended pseudometric `∑ i, c i * edist (x i) (y i)` on a finite product.
A coordinate of weight zero contributes zero even at infinite distance. -/
@[instance_reducible]
noncomputable def pseudoEMetricSpaceWeightedPi (c : ι → ℝ≥0) :
    PseudoEMetricSpace (∀ i, X i) where
  edist x y := ∑ i, (c i : ℝ≥0∞) * edist (x i) (y i)
  edist_self x := by simp
  edist_comm x y := by simp only [edist_comm]
  edist_triangle x y z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_right (edist_triangle (x i) (y i) (z i)) _

/-- The distance for the weighted sum extended pseudometric. -/
@[simp]
theorem pseudoEMetricSpaceWeightedPi_edist (c : ι → ℝ≥0) (x y : ∀ i, X i) :
    (pseudoEMetricSpaceWeightedPi c).edist x y = ∑ i, (c i : ℝ≥0∞) * edist (x i) (y i) :=
  (rfl)

end TauCeti
