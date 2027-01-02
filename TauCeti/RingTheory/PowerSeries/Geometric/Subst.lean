/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Geometric substitutions `t ↦ t / (1 - a t)`

Weighting this substitution by `(1 - a t)⁻ᵐ⁻¹` gives a shifted binomial transform.
For `m = 0` it takes the geometric series in `b t` to that in `(a + b) t`.

The power series `t / (1 - t) = t + t² + ⋯` and `t / (1 + t) = t - t² + ⋯` are written
`X * mk 1` and `X * mk fun n => (-1) ^ n`. Both have zero constant coefficient, so they can be
substituted into any power series, and the two substitutions are mutually inverse. The powers of
`t / (1 - t)` have binomial coefficients: `[tⁿ⁺¹] (t / (1 - t)) ^ (j + 1) = (n choose j)`.

These substitutions relate the λ-operations and the γ-operations of a pre-λ structure.

Substituting a series `a` into the geometric series `mk 1 = ∑ Xⁿ` itself gives the inverse of
`1 - a`, in any number of variables.

## Main results

* `PowerSeries.eq_subst_mk_one_of_one_sub_mul_eq_one`: the inverse of `1 - a` is the geometric
  series `∑ aⁿ`.
* `PowerSeries.coeff_mk_pow_pow_succ_mul_subst_X_mul_mk_pow`: the shifted binomial transform.
* `PowerSeries.mk_pow_mul_subst_mk_pow`: the binomial transform of a geometric series.
* `PowerSeries.coeff_mk_pow_pow_mul_C_mul_X_mul_mk_pow`: the product with a geometric tail.
* `PowerSeries.coeff_succ_X_mul_mk_one_pow_succ`: the coefficients of the powers of `t / (1 - t)`.
* `PowerSeries.X_mul_mk_one_subst_X_mul_mk_neg_one_pow`: `(t / (1 - t)) ∘ (t / (1 + t)) = t`.
* `PowerSeries.X_mul_mk_neg_one_pow_subst_X_mul_mk_one`: `(t / (1 + t)) ∘ (t / (1 - t)) = t`.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The inverse of `1 - a` is the geometric series `∑ aⁿ`, for every series `a`, in any number of
variables, that can be substituted into a power series. -/
theorem eq_subst_mk_one_of_one_sub_mul_eq_one {τ : Type*} {a F : MvPowerSeries τ R}
    (ha : HasSubst a) (h : (1 - a) * F = 1) : F = (mk 1 : R⟦X⟧).subst a := by
  have hG := congrArg (substAlgHom ha) (mk_one_mul_one_sub_eq_one R)
  rw [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at hG
  exact (left_inv_eq_right_inv hG h).symm

/-- The coefficient of `Xⁿ` in `(1 - a X)⁻ᵐ⁻¹ f(X / (1 - a X))` is the binomial transform
with upper index shifted by `m`. The coefficients of `f` may lie in the base ring. -/
theorem coeff_mk_pow_pow_succ_mul_subst_X_mul_mk_pow {S : Type*} [CommRing S] [Algebra R S]
    (f : R⟦X⟧) (a : S) (m n : ℕ) :
    coeff n (mk (a ^ ·) ^ (m + 1) * f.subst (X * mk (a ^ ·) : S⟦X⟧)) =
      ∑ i ∈ Finset.range (n + 1), coeff (n - i) f • (((m + n).choose i : S) * a ^ i) := by
  rw [coeff_mul_subst_eq_sum_range _ _ (by simp), ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  -- The term of index n - i contributes a shift by n - i and a geometric power.
  rw [Nat.add_sub_cancel, mul_pow, mul_left_comm, ← pow_add, add_right_comm m 1]
  rw [coeff_X_pow_mul', ite_eq_left (Nat.sub_le n i), Nat.sub_sub_self hin]
  have hsum : m + (n - i) + i = m + n := by omega
  rw [mk_pow_pow_succ, coeff_mk, hsum, Nat.choose_symm_of_eq_add hsum.symm]

/-- Substituting `X / (1 - a X)` into `1 / (1 - b X)` and multiplying by `1 / (1 - a X)`
gives `1 / (1 - (a + b) X)`. -/
@[simp] theorem mk_pow_mul_subst_mk_pow (a b : R) :
    mk (a ^ ·) * (mk (b ^ ·)).subst (X * mk (a ^ ·) : R⟦X⟧) = mk ((a + b) ^ ·) := by
  ext n
  have h := coeff_mk_pow_pow_succ_mul_subst_X_mul_mk_pow (mk (b ^ ·)) a 0 n
  simp only [zero_add, pow_one, coeff_mk, smul_eq_mul] at h
  rw [h, coeff_mk, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The coefficient of `Xⁿ` in `b X / ((1 - a X)ᵐ (1 - b X))`. The two powers in the sum
correspond to the geometric series in `b X` and its constant term. -/
theorem coeff_mk_pow_pow_mul_C_mul_X_mul_mk_pow (a b : R) (m n : ℕ) :
    coeff n (mk (a ^ ·) ^ m * (C b * X * mk (b ^ ·))) =
      ∑ i ∈ Finset.range n, ((m + n).choose i : R) * a ^ i *
        ((b - a) ^ (n - i) - (-a) ^ (n - i)) := by
  -- Transform the difference of the geometric series with parameters b - a and -a.
  let f := mk ((b - a) ^ ·) - mk ((-a) ^ ·)
  have hzero : mk ((0 : R) ^ ·) = 1 := by
    simpa using TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (0 : R)
  have htail : mk (a ^ ·) * f.subst (X * mk (a ^ ·) : R⟦X⟧) = C b * X * mk (b ^ ·) := by
    have h := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one b
    rw [mul_sub, mul_one] at h
    dsimp only [f]
    rw [subst_sub (HasSubst.of_constantCoeff_zero' (by simp)), mul_sub]
    simp only [mk_pow_mul_subst_mk_pow, add_sub_cancel, add_neg_cancel, hzero]
    rw [← h, sub_sub_cancel, mul_comm]
  rw [← htail, ← mul_assoc, ← pow_succ, coeff_mk_pow_pow_succ_mul_subst_X_mul_mk_pow,
    Finset.sum_range_succ]
  simp only [f, map_sub, coeff_mk, Nat.sub_self, pow_zero, sub_self, zero_smul, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]

/-- The series `t / (1 - t) = X * mk 1` can be substituted into any power series. -/
theorem hasSubst_X_mul_mk_one : HasSubst (X * mk 1 : R⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp)

/-- The series `t / (1 + t) = X * mk fun n => (-1) ^ n` can be substituted into any power
series. -/
theorem hasSubst_X_mul_mk_neg_one_pow : HasSubst (X * mk fun n => (-1 : R) ^ n : R⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp)

/-- The coefficients of the powers of `t / (1 - t) = t + t² + ⋯`:
`[tⁿ⁺¹] (t / (1 - t)) ^ (j + 1) = (n choose j)`. -/
theorem coeff_succ_X_mul_mk_one_pow_succ (n j : ℕ) :
    coeff (n + 1) ((X * mk 1 : R⟦X⟧) ^ (j + 1)) = n.choose j := by
  rw [mul_pow, mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mk, show j + (n + 1 - (j + 1)) = n by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The substitution `t ↦ t / (1 + t)` undoes `t ↦ t / (1 - t)`:
`(t / (1 - t)) ∘ (t / (1 + t)) = t`. -/
theorem X_mul_mk_one_subst_X_mul_mk_neg_one_pow :
    (X * mk 1 : R⟦X⟧).subst (X * mk fun n => (-1 : R) ^ n : R⟦X⟧) = X := by
  set a : R⟦X⟧ := X * mk fun n => (-1 : R) ^ n
  have ha : HasSubst a := hasSubst_X_mul_mk_neg_one_pow
  -- the image `u` of `1 / (1 - t)` satisfies `u (1 - a) = 1`, where `1 - a = 1 / (1 + t)`
  have hu := congrArg (fun f : R⟦X⟧ => f.subst a) (mk_one_mul_one_sub_eq_one R)
  rw [subst_mul ha, subst_sub ha, subst_X ha, subst_one] at hu
  have hm := mk_neg_one_pow_mul_one_add_eq_one R
  rw [subst_mul ha, subst_X ha]
  -- with `m = mk fun n => (-1) ^ n`, so that `a = t m`:
  -- `a u - t = t u (m (1 + t) - 1) + t (u (1 - a) - 1)`
  linear_combination (X : R⟦X⟧) * (mk 1 : R⟦X⟧).subst a * hm + X * hu

/-- The substitution `t ↦ t / (1 - t)` undoes `t ↦ t / (1 + t)`:
`(t / (1 + t)) ∘ (t / (1 - t)) = t`. -/
theorem X_mul_mk_neg_one_pow_subst_X_mul_mk_one :
    (X * mk fun n => (-1 : R) ^ n : R⟦X⟧).subst (X * mk 1 : R⟦X⟧) = X := by
  set a : R⟦X⟧ := X * mk 1
  have ha : HasSubst a := hasSubst_X_mul_mk_one
  -- the image `v` of `1 / (1 + t)` satisfies `v (1 + a) = 1`, where `1 + a = 1 / (1 - t)`
  have hv := congrArg (fun f : R⟦X⟧ => f.subst a) (mk_neg_one_pow_mul_one_add_eq_one R)
  rw [subst_mul ha, subst_add ha, subst_X ha, subst_one] at hv
  have hm := mk_one_mul_one_sub_eq_one R
  rw [subst_mul ha, subst_X ha]
  -- with `g = mk 1`, so that `a = t g`:
  -- `a v - t = t v (g (1 - t) - 1) + t (v (1 + a) - 1)`
  linear_combination (X : R⟦X⟧) * (mk fun n => (-1 : R) ^ n : R⟦X⟧).subst a * hm + X * hv

end PowerSeries
