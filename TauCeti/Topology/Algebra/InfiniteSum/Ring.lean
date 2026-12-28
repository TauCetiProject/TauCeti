/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Group.Units.Opposite

/-!
# Infinite sums in semirings and division rings

`IsUnit.hasSum_mul_right_iff` extends Mathlib's `hasSum_mul_right_iff` to units in a semiring
with continuous right multiplication. It works for any summation filter.

In a topological division ring, shifting the coefficients of a power series by one does not change
its summability at a point (`TauCeti.summable_succ_mul_pow_iff`).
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

/-- Shifting the coefficients of a power series by one does not change its summability at a point
`x`, including `x = 0`, where both series are summable. -/
theorem TauCeti.summable_succ_mul_pow_iff {K : Type*} [DivisionRing K] [TopologicalSpace K]
    [IsTopologicalRing K] {c : ℕ → K} {x : K} :
    (Summable fun k ↦ c (k + 1) * x ^ k) ↔ Summable fun k ↦ c k * x ^ k := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h (b : ℕ → K) : Summable fun k ↦ b k * (0 : K) ^ k :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all
    exact iff_of_true (h _) (h c)
  · rw [← summable_nat_add_iff (f := fun k ↦ c k * x ^ k) 1, ← summable_mul_right_iff hx]
    simp only [pow_succ, mul_assoc]
