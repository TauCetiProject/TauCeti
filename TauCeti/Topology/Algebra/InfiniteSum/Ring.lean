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

In a topological division ring, shifting the coefficients of a power series does not change its
summability at a point (`TauCeti.summable_nat_add_mul_pow_iff`). If the first `m` coefficients
vanish, then the factor `x ^ m` can be taken out of the sum
(`TauCeti.tsum_mul_pow_eq_tsum_nat_add_mul_pow`). In a semiring with continuous addition and
continuous right multiplication, summability of `n * f n * r ^ n` and `f n * r ^ n` yields
summability of `(n + 1) * f n * r ^ (n + 1)` (`TauCeti.summable_add_one_mul_pow_succ`).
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

/-- Shifting the coefficients of a power series by `m` does not change its summability at a point
`x`, including `x = 0`, where both series are summable. -/
theorem TauCeti.summable_nat_add_mul_pow_iff {K : Type*} [DivisionRing K] [TopologicalSpace K]
    [IsTopologicalRing K] {c : ℕ → K} {x : K} (m : ℕ) :
    (Summable fun k ↦ c (k + m) * x ^ k) ↔ Summable fun k ↦ c k * x ^ k := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h (b : ℕ → K) : Summable fun k ↦ b k * (0 : K) ^ k :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all
    exact iff_of_true (h _) (h c)
  · rw [← summable_nat_add_iff (f := fun k ↦ c k * x ^ k) m,
      ← summable_mul_right_iff (pow_ne_zero m hx)]
    simp only [pow_add, mul_assoc]

/-- If the coefficients of a power series vanish below the degree `m`, then its sum at `x` is the
sum of the series with coefficients shifted by `m`, multiplied by `x ^ m`. No summability is
needed: if one series is not summable at `x`, then both sides are zero. -/
theorem TauCeti.tsum_mul_pow_eq_tsum_nat_add_mul_pow {K : Type*} [DivisionSemiring K]
    [TopologicalSpace K] [IsTopologicalSemiring K] [T2Space K] {c : ℕ → K} {m : ℕ}
    (hc : ∀ k < m, c k = 0) (x : K) :
    ∑' k, c k * x ^ k = (∑' k, c (k + m) * x ^ k) * x ^ m := by
  rw [← tsum_mul_right, ← (add_left_injective m).tsum_eq fun k hk ↦ ?_]
  · simp only [pow_add, mul_assoc]
  · have hkm : m ≤ k := not_lt.1 fun h ↦ hk (by simp [hc k h])
    exact ⟨k - m, Nat.sub_add_cancel hkm⟩

/-- Summability of `n * f n * r ^ n` and `f n * r ^ n` yields summability of
`(n + 1) * f n * r ^ (n + 1)`. Only continuous addition and continuous right multiplication are
needed. -/
theorem TauCeti.summable_add_one_mul_pow_succ {R : Type*} [Semiring R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousConstSMul Rᵐᵒᵖ R] {L : SummationFilter ℕ} {f : ℕ → R} {r : R}
    (hnf : Summable (fun n : ℕ ↦ (n : R) * f n * r ^ n) L)
    (hf : Summable (fun n : ℕ ↦ f n * r ^ n) L) :
    Summable (fun n : ℕ ↦ ((n : R) + 1) * f n * r ^ (n + 1)) L := by
  obtain ⟨a, ha⟩ := hnf.add hf
  refine ⟨a * r, ?_⟩
  have hr : HasSum (fun n : ℕ ↦ ((n : R) * f n * r ^ n + f n * r ^ n) * r) (a * r) L := by
    simp only [HasSum, ← Finset.sum_mul]
    simpa only [op_smul_eq_mul] using ha.const_smul (MulOpposite.op r)
  refine hr.congr_fun fun n ↦ ?_
  rw [add_mul, one_mul, pow_succ, ← mul_assoc, ← add_mul]
