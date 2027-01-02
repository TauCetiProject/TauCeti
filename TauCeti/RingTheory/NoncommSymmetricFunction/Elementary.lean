/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.NoncommSymmetricFunction.Grading
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Algebra.Ring.Parity

/-!
# The noncommutative elementary symmetric functions

Over a commutative ring `R`, the noncommutative elementary symmetric functions `E_n` in the ring
`NSym` of noncommutative symmetric functions are defined by `E(-t) = H(t)⁻¹`, where
`H(t) = ∑ₙ H_n tⁿ` and `E(t) = ∑ₙ E_n tⁿ` are power series with coefficients in `NSym`. Since
`H(t)` has constant coefficient `1` it is invertible, and its inverse is two-sided although
`NSym` is not commutative. Comparing coefficients gives the two relations

* `∑_{i + j = n} (-1)^i E_i H_j = 0` for `n ≥ 1`, which determine the `E_n` recursively from
  `E₀ = 1`, and
* `∑_{i + j = n} H_i (-1)^j E_j = 0` for `n ≥ 1`, the same relation with the factors in the other
  order.

The elementary functions are the values of the antipode on the complete homogeneous functions,
`S(H_n) = (-1)ⁿ E_n` (`TauCeti.RingTheory.NoncommSymmetricFunction.HopfAlgebra`), and they map
to the elementary symmetric functions `e_n` under the projection onto the commutative symmetric
functions (`TauCeti.RingTheory.NoncommSymmetricFunction.SymmetricFunction`). They are also the
ribbon functions of the compositions `(1, …, 1)`
(`TauCeti.RingTheory.NoncommSymmetricFunction.Ribbon`).

## Main definitions

* `TauCeti.NoncommSymmetricFunction.esymm R n`: the noncommutative elementary symmetric
  function `E_n`.

## Main results

* `TauCeti.NoncommSymmetricFunction.coeff_invOfUnit_mk_hsymm`: `E(-t) = H(t)⁻¹`, coefficientwise.
* `TauCeti.NoncommSymmetricFunction.sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm`:
  `∑_{i + j = n} (-1)^i E_i H_j = δ_{n0}`.
* `TauCeti.NoncommSymmetricFunction.sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm`:
  `∑_{i + j = n} H_i (-1)^j E_j = δ_{n0}`.
* `TauCeti.NoncommSymmetricFunction.esymm_eq_neg_sum`: the recursion expressing `E_n` through
  the `E_i` with `i < n`.
* `TauCeti.NoncommSymmetricFunction.esymm_mem_homogeneousSubmodule`: `E_n` lies in degree `n`.
* `TauCeti.NoncommSymmetricFunction.esymm_two`: `E₂ = H₁ H₁ - H₂`.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348, Definition 3.1.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4.
-/

public section

open Finset PowerSeries

namespace TauCeti

namespace NoncommSymmetricFunction

variable (R : Type*) [CommRing R]

/-- The **noncommutative elementary symmetric function** `E_n`, defined by `E(-t) = H(t)⁻¹`: the
coefficient of `tⁿ` in the inverse of the power series `H(t) = ∑ₙ H_n tⁿ` is `(-1)ⁿ E_n`. The
`E_n` are characterized by `E₀ = 1` and
`∑_{i + j = n} (-1)^i E_i H_j = 0` for `n ≥ 1`
(`TauCeti.NoncommSymmetricFunction.sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm`). -/
noncomputable def esymm (n : ℕ) : NoncommSymmetricFunction R :=
  (-1) ^ n * coeff n (invOfUnit (mk (hsymm R)) 1)

/-- **`E(-t) = H(t)⁻¹`**: the coefficient of `tⁿ` in the inverse of `H(t) = ∑ₙ H_n tⁿ` is
`(-1)ⁿ E_n`. -/
theorem coeff_invOfUnit_mk_hsymm (n : ℕ) :
    coeff n (invOfUnit (mk (hsymm R)) 1) = (-1) ^ n * esymm R n := by
  rw [esymm, neg_one_pow_mul_neg_one_pow_mul]

private theorem constantCoeff_mk_hsymm :
    constantCoeff (mk (hsymm R)) = ((1 : (NoncommSymmetricFunction R)ˣ) : _) := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- **The defining relation of the `E_n`**: `∑_{i + j = n} (-1)^i E_i H_j` is `1` for `n = 0`
and `0` otherwise. This is the coefficient of `tⁿ` in `E(-t) H(t) = 1`. -/
theorem sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm (n : ℕ) :
    ∑ p ∈ antidiagonal n, (-1) ^ p.1 * esymm R p.1 * hsymm R p.2 = if n = 0 then 1 else 0 := by
  have h := congrArg (coeff n) (invOfUnit_mul _ _ (constantCoeff_mk_hsymm R))
  rw [coeff_mul, coeff_one] at h
  simpa only [coeff_invOfUnit_mk_hsymm, coeff_mk] using h

/-- **The relation `H(t) E(-t) = 1`**: `∑_{i + j = n} H_i (-1)^j E_j` is `1` for `n = 0` and `0`
otherwise. Although `NSym` is not commutative, the inverse of `H(t)` is two-sided, so this holds
with the factors in this order too. -/
theorem sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (n : ℕ) :
    ∑ p ∈ antidiagonal n, hsymm R p.1 * ((-1) ^ p.2 * esymm R p.2) =
      if n = 0 then 1 else 0 := by
  have h := congrArg (coeff n) (mul_invOfUnit _ _ (constantCoeff_mk_hsymm R))
  rw [coeff_mul, coeff_one] at h
  simpa only [coeff_invOfUnit_mk_hsymm, coeff_mk] using h

/-- `E₀ = 1`. -/
@[simp]
theorem esymm_zero : esymm R 0 = 1 := by
  simpa using sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm R 0

/-- **The recursion for the `E_n`**: for `n ≥ 1`,
`E_n = -∑_{i < n} (-1)^(n + i) E_i H_(n - i)`. -/
theorem esymm_eq_neg_sum {n : ℕ} (hn : n ≠ 0) :
    esymm R n = -∑ i ∈ range n, (-1) ^ (n + i) * esymm R i * hsymm R (n - i) := by
  have h := sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm R n
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (-1) ^ i * esymm R i * hsymm R j),
    sum_range_succ, Nat.sub_self, hsymm_zero, mul_one, ite_eq_right hn, add_eq_zero_iff_eq_neg] at h
  rw [← neg_one_pow_mul_neg_one_pow_mul n (esymm R n), neg_eq_iff_eq_neg.mp h.symm, mul_neg,
    mul_sum]
  simp only [← mul_assoc, ← pow_add]

/-- `E₁ = H₁`. -/
@[simp]
theorem esymm_one : esymm R 1 = hsymm R 1 := by
  simp [esymm_eq_neg_sum R one_ne_zero]

/-- `E₂ = H₁ H₁ - H₂`. -/
theorem esymm_two : esymm R 2 = hsymm R 1 * hsymm R 1 - hsymm R 2 := by
  rw [esymm_eq_neg_sum R two_ne_zero]
  simp only [sum_range_succ, range_one, sum_singleton, pow_succ, pow_zero, mul_neg, mul_one,
    neg_neg, esymm_zero, tsub_zero, one_mul, Nat.reduceAdd, esymm_one, neg_mul,
    Nat.add_one_sub_one, neg_add_rev]
  abel

/-- **`E_n` lies in degree `n`.** -/
@[simp]
theorem esymm_mem_homogeneousSubmodule (n : ℕ) : esymm R n ∈ homogeneousSubmodule R n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | hn := eq_or_ne n 0
    · simpa using SetLike.GradedOne.one_mem (A := homogeneousSubmodule R)
    rw [esymm_eq_neg_sum R hn]
    refine neg_mem (sum_mem fun i hi => ?_)
    have hi : i < n := mem_range.mp hi
    have hE : (-1) ^ (n + i) * esymm R i ∈ homogeneousSubmodule R i :=
      neg_one_pow_smul_mem (R := NoncommSymmetricFunction R) (ih i hi) (n + i)
    have h := SetLike.GradedMul.mul_mem hE (hsymm_mem_homogeneousSubmodule R (n - i))
    rwa [Nat.add_sub_cancel' hi.le] at h

end NoncommSymmetricFunction

end TauCeti
