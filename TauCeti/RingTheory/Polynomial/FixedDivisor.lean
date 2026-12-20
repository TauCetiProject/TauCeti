/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Combinatorics.Enumerative.Stirling.Basic

/-!
# The fixed divisor of a primitive polynomial

Let `f` be a polynomial of degree at most `m` over a ring `R`. Newton's forward-difference
formula, multiplied by `m!`, is the identity
`m! f = ∑_{k ≤ m} (m! / k!) (Δᵏ f)(0) X (X - 1) ⋯ (X - k + 1)` in `R[X]`. The differences
`(Δᵏ f)(0)`, `k ≤ m`, are integer combinations of the values `f(0), …, f(m)`, so a common divisor of
these values divides every coefficient of `m! f`. If `f` is primitive and `R` is a commutative
ring with greatest common divisors, it divides `m!`.

In particular an integer that divides all values at integers of a primitive polynomial `f ∈ ℤ[X]`
divides `(deg f)!`. The polynomial `X (X - 1) ⋯ (X - m + 1)`, whose values are divisible by `m!`,
shows that the bound is attained.

## Main results

* `Polynomial.factorial_smul_eq_sum_fwdDiff_smul_descPochhammer`: Newton's formula for `m! f`.
* `Polynomial.dvd_factorial_mul_coeff_of_forall_dvd_eval`: a common divisor of `f(0), …, f(m)`
  divides the coefficients of `m! f`.
* `Polynomial.IsPrimitive.dvd_factorial_of_forall_le_dvd_eval`: a common divisor of
  `f(0), …, f(deg f)` divides `(deg f)!` if `f` is primitive.
* `Polynomial.IsPrimitive.dvd_factorial_of_forall_dvd_eval`: the fixed divisor of a primitive
  polynomial with integer coefficients divides `(deg f)!`.

## References

* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Springer, Part VIII, Problems 85
  and 86, p. 129.
* B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
  `POLY/IntegerPolynomial/IntegerValued.lean`.
-/

public section

open Finset
open scoped fwdDiff Nat

namespace Polynomial

/-- **Newton's forward-difference formula**, with cleared denominators: if `f` has degree at most
`m`, then `m! f = ∑_{k ≤ m} (m! / k!) (Δᵏ f)(0) X (X - 1) ⋯ (X - k + 1)`, over any ring. -/
theorem factorial_smul_eq_sum_fwdDiff_smul_descPochhammer {R : Type*} [Ring R] {f : R[X]}
    {m : ℕ} (hf : f.natDegree ≤ m) :
    m ! • f = ∑ k ∈ range (m + 1),
      (m ! / k !) • (Δ_[1]^[k] (fun x ↦ f.eval x) 0 • descPochhammer R k) := by
  -- Both sides are linear in `f`. The `k`-th difference of `X ^ i` at `0` is `k! S(i, k)`, where
  -- `S(i, k)` is the coordinate of `X ^ i` in the basis of falling factorials.
  refine induction_with_natDegree_le (fun f ↦ m ! • f = ∑ k ∈ range (m + 1),
    (m ! / k !) • (Δ_[1]^[k] (fun x ↦ f.eval x) 0 • descPochhammer R k)) m ?_ ?_ ?_ f hf
  · simp [fwdDiff_iter_eq_sum_shift]
  · intro i r _ hi
    have hD (k : ℕ) : Δ_[1]^[k] (fun x ↦ (C r * X ^ i : R[X]).eval x) 0 =
        r * (k ! * i.stirlingSecond k) := by
      have hr : (fun x ↦ (C r * X ^ i : R[X]).eval x) = r • fun x : R ↦ x ^ i := by
        ext x
        rw [C_mul_X_pow_eq_monomial, eval_monomial, Pi.smul_apply, smul_eq_mul]
      rw [hr, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul,
        TauCeti.fwdDiff_iter_pow_apply_zero]
    simp only [hD]
    rw [TauCeti.X_pow_eq_sum_stirlingSecond_mul_descPochhammer, mul_sum, smul_sum]
    refine sum_subset_zero_on_sdiff (range_mono (by omega)) (fun k hk ↦ ?_) fun k hk ↦ ?_
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by simp only [mem_sdiff, mem_range] at hk; omega)]
      simp
    · obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (by rw [mem_range] at hk; omega : k ≤ m)
      rw [ha, Nat.mul_div_cancel_left _ k.factorial_pos, smul_eq_C_mul, C_mul, C_mul, C_eq_natCast,
        C_eq_natCast, ← nsmul_eq_mul (k !), mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm a,
        mul_assoc]
  · intro f g _ _ hf hg
    have hD (k : ℕ) : Δ_[1]^[k] (fun x ↦ (f + g).eval x) 0 =
        Δ_[1]^[k] (fun x ↦ f.eval x) 0 + Δ_[1]^[k] (fun x ↦ g.eval x) 0 := by
      simp [fwdDiff_iter_eq_sum_shift, sum_add_distrib]
    simp only [hD, add_smul, smul_add, sum_add_distrib, hf, hg]

/-- If `d` divides the values `f(0), …, f(m)` of a polynomial `f` of degree at most `m`, it divides
the coefficients of `m! f`. In a noncommutative ring `d ∣ a` means that `a` is in `d R`. -/
theorem dvd_factorial_mul_coeff_of_forall_dvd_eval {R : Type*} [Ring R] {f : R[X]} {m : ℕ}
    (hf : f.natDegree ≤ m) {d : R} (hd : ∀ n ≤ m, d ∣ f.eval (n : R)) (i : ℕ) :
    d ∣ m ! * f.coeff i := by
  rw [← nsmul_eq_mul, ← AddMonoidAlgebra.coeff_smul_apply,
    factorial_smul_eq_sum_fwdDiff_smul_descPochhammer hf, finsetSum_coeff]
  refine dvd_sum fun k hk ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul',
    smul_eq_mul]
  refine ((?_ : d ∣ _).mul_right _).mul_right _
  rw [fwdDiff_iter_eq_sum_shift]
  refine dvd_sum fun j hj ↦ ?_
  rw [zsmul_eq_mul', zero_add, nsmul_one]
  exact (hd j (by rw [mem_range] at hj hk; omega)).mul_right _

/-- If `d` divides the values `f(0), …, f(deg f)` of a primitive polynomial `f` over a ring with
greatest common divisors, it divides `(deg f)!`. -/
theorem IsPrimitive.dvd_factorial_of_forall_le_dvd_eval {R : Type*} [CommRing R]
    [IsGCDMonoid R] {f : R[X]} (hf : f.IsPrimitive) {d : R}
    (hd : ∀ n ≤ f.natDegree, d ∣ f.eval (n : R)) : d ∣ (f.natDegree ! : R) := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  have h : d ∣ f.support.gcd fun i ↦ (f.natDegree ! : R) * f.coeff i := dvd_gcd fun i _ ↦
    dvd_factorial_mul_coeff_of_forall_dvd_eval le_rfl hd i
  have h' := h.trans (Finset.gcd_mul_left' ..).dvd
  rwa [← content, hf.content_eq_one, mul_one] at h'

/-- **The fixed divisor of a primitive polynomial divides `(deg f)!`** (from Pólya–Szegő,
Part VIII, Problem 86, p. 129): an integer that divides all values at integers of a primitive
`f ∈ ℤ[X]` divides `(deg f)!`. -/
theorem IsPrimitive.dvd_factorial_of_forall_dvd_eval {f : ℤ[X]} (hf : f.IsPrimitive) {d : ℤ}
    (hd : ∀ n : ℤ, d ∣ f.eval n) : d ∣ (f.natDegree ! : ℤ) := by
  exact_mod_cast hf.dvd_factorial_of_forall_le_dvd_eval fun n _ ↦ hd n

end Polynomial
