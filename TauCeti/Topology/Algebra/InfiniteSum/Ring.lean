/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Group.Units.Opposite

/-!
# Infinite sums in semirings

`IsUnit.hasSum_mul_right_iff` extends Mathlib's `hasSum_mul_right_iff` to units in a semiring
with continuous right multiplication. It works for any summation filter.
-/

public section

/-- Right multiplication by a unit preserves and reflects sums. Only multiplication by fixed
elements on the right needs to be continuous, with no continuity assumption on addition. -/
theorem IsUnit.hasSum_mul_right_iff {ι R : Type*} [Semiring R] [TopologicalSpace R]
    [ContinuousConstSMul Rᵐᵒᵖ R] {L : SummationFilter ι} {f : ι → R} {a c : R} (hc : IsUnit c) :
    HasSum (fun i ↦ f i * c) (a * c) L ↔ HasSum f a L := by
  simp only [HasSum, ← Finset.sum_mul]
  simpa only [op_smul_eq_mul] using
    hc.op.tendsto_const_smul_iff (f := fun s : Finset ι ↦ ∑ i ∈ s, f i) (a := a) (l := L.filter)
