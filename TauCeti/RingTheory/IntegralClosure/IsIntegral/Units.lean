/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.Algebra.Polynomial.Reverse

/-!
# Annihilating polynomials of units with integral inverses

If `y` is a unit of a (possibly noncommutative) `K`-algebra `A` whose inverse is integral over the
commutative ring `K`, reversing a monic polynomial annihilating `y⁻¹` produces a polynomial
`p : K[X]` with constant term `p.coeff 0 = 1` and `Polynomial.aeval y p = 0`
(`IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero`).

## Main results

* `IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero`: a unit `y` with `IsIntegral K (↑hy.unit⁻¹)`
  is annihilated by a polynomial `p : K[X]` with `p.coeff 0 = 1`.
-/

public section

open Polynomial

/-- If `y` is a unit of an algebra `A` over a commutative ring `K` and its inverse is integral
over `K`, then `y` is annihilated by a polynomial `p : K[X]` with constant term `p.coeff 0 = 1`. -/
theorem IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero {K A : Type*} [CommRing K] [Ring A]
    [Algebra K A] {y : A} (hy : IsUnit y) (hy_int : IsIntegral K (↑hy.unit⁻¹ : A)) :
    ∃ p : K[X], p.coeff 0 = 1 ∧ aeval y p = 0 := by
  obtain ⟨r, hr_monic, hr⟩ := hy_int
  refine ⟨r.reverse, ?_, ?_⟩
  · rw [coeff_zero_reverse, hr_monic.leadingCoeff]
  · have hrev : aeval y r.reverse = y ^ r.natDegree * aeval (↑hy.unit⁻¹ : A) r := by
      rw [aeval_eq_sum_range' (lt_of_le_of_lt (reverse_natDegree_le r) (Nat.lt_succ_self _)),
        aeval_eq_sum_range, Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ r.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hcomm : Commute y (↑hy.unit⁻¹ : A) := by simp [Commute, SemiconjBy]
      have hpow : y ^ r.natDegree * (↑hy.unit⁻¹ : A) ^ k = y ^ (r.natDegree - k) := by
        calc y ^ r.natDegree * (↑hy.unit⁻¹ : A) ^ k
            = y ^ (r.natDegree - k) * (y * ↑hy.unit⁻¹) ^ k := by
              rw [hcomm.mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk']
          _ = y ^ (r.natDegree - k) := by simp
      simp only [Nat.succ_sub_one, r.coeff_reverse, revAt_le (Nat.sub_le _ _),
        Nat.sub_sub_self hk', mul_smul_comm, hpow]
    rw [hrev, aeval_def, hr, mul_zero]
