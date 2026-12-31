/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Content
import TauCeti.Algebra.Group.ForwardDiff.Basic

/-!
# The fixed divisor of a primitive polynomial

Let `f` be a polynomial of degree at most `m` over a ring `R`. Newton's forward-difference
formula, multiplied by `m!`, is the identity
`m! f = ∑_{k ≤ m} (m! / k!) (Δᵏ f)(0) X (X - 1) ⋯ (X - k + 1)` in `R[X]`. The differences
`(Δᵏ f)(0)`, `k ≤ m`, are integer combinations of the values `f(0), …, f(m)`, so a common divisor of
these values divides every coefficient of `m! f`. If `f` is primitive and `R` is a commutative
ring satisfying `IsGCDMonoid R`, it divides `m!`.

In particular an integer that divides all values at integers of a primitive polynomial `f ∈ ℤ[X]`
divides `(deg f)!`. The polynomial `X (X - 1) ⋯ (X - m + 1)`, whose values are divisible by `m!`,
shows that the bound is attained.

## Main results

* `TauCeti.forall_dvd_sum_mul_natCast_choose_iff_forall_dvd`: the values at natural numbers of a
  binomial expansion over a ring have the same common divisors as its coordinates.
* `TauCeti.forall_dvd_sum_mul_choose_iff_forall_dvd`: the corresponding result for values at
  all elements of a binomial ring, in particular at all integers.
* `Polynomial.dvd_factorial_mul_coeff_of_forall_le_dvd_eval`: a common divisor of `f(0), …, f(m)`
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

/-- If `d` divides the values `f(0), …, f(m)` of a polynomial `f` of degree at most `m`, it divides
the coefficients of `m! f`. In a noncommutative ring `d ∣ a` means that `a` is in `d R`. -/
theorem dvd_factorial_mul_coeff_of_forall_le_dvd_eval {R : Type*} [Ring R] (f : R[X]) {m : ℕ}
    (hf : f.natDegree ≤ m) {d : R} (hd : ∀ n ≤ m, d ∣ f.eval (n : R)) (i : ℕ) :
    d ∣ m ! * f.coeff i := by
  rw [← nsmul_eq_mul]
  obtain ⟨r, hr⟩ := f.factorial_smul_coeff_mem_of_forall_le_eval_mem hf
    (AddMonoidHom.mulLeft d).range (fun n hn ↦ (hd n hn).imp fun _ he ↦ he.symm) i
  exact ⟨r, hr.symm⟩

/-- If `d` divides the values `f(0), …, f(deg f)` of a primitive polynomial `f` over a
commutative ring `R` satisfying `IsGCDMonoid R`, it divides `(deg f)!`. -/
theorem IsPrimitive.dvd_factorial_of_forall_le_dvd_eval {R : Type*} [CommRing R]
    [IsGCDMonoid R] {f : R[X]} (hf : f.IsPrimitive) {d : R}
    (hd : ∀ n ≤ f.natDegree, d ∣ f.eval (n : R)) : d ∣ (f.natDegree ! : R) := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  have h : d ∣ f.support.gcd fun i ↦ (f.natDegree ! : R) * f.coeff i := dvd_gcd fun i _ ↦
    dvd_factorial_mul_coeff_of_forall_le_dvd_eval f le_rfl hd i
  have h' := h.trans (Finset.gcd_mul_left' ..).dvd
  rwa [← content, hf.content_eq_one, mul_one] at h'

/-- **The fixed divisor of a primitive polynomial divides `(deg f)!`** (from Pólya–Szegő,
Part VIII, Problem 86, p. 129): an integer that divides all values at integers of a primitive
`f ∈ ℤ[X]` divides `(deg f)!`. -/
theorem IsPrimitive.dvd_factorial_of_forall_dvd_eval {f : ℤ[X]} (hf : f.IsPrimitive) {d : ℤ}
    (hd : ∀ n : ℤ, d ∣ f.eval n) : d ∣ (f.natDegree ! : ℤ) := by
  exact_mod_cast hf.dvd_factorial_of_forall_le_dvd_eval fun n _ ↦ hd n

end Polynomial

namespace TauCeti

/-- The common divisors of a finite binomial expansion evaluated at natural numbers are
exactly the common divisors of its coefficients. -/
theorem forall_dvd_sum_mul_natCast_choose_iff_forall_dvd {R : Type*} [Ring R]
    {s : Finset ℕ} {c : ℕ → R} {d : R} :
    (∀ n : ℕ, d ∣ ∑ k ∈ s, c k * (n.choose k : R)) ↔ ∀ k ∈ s, d ∣ c k := by
  refine ⟨fun h k hk ↦ ?_, fun h n ↦ dvd_sum fun k hk ↦ (h k hk).mul_right _⟩
  let v : ℕ → R := ∑ j ∈ s, c j • (fun n : ℕ ↦ (n.choose j : R))
  have hd : d ∣ Δ_[1]^[k] v 0 := by
    refine dvd_fwdDiff_iter_of_forall_dvd fun n _ ↦ ?_
    simpa [v, Finset.sum_apply] using h n
  have hchoose (j : ℕ) :
      Δ_[1]^[k] (fun n : ℕ ↦ (n.choose j : R)) 0 = if k = j then 1 else 0 := by
    simpa [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul] using
      sum_range_neg_one_pow_sub_mul_choose_mul_choose (R := R) k j
  simp only [v, fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul, Finset.sum_apply,
    Pi.smul_apply, hchoose] at hd
  simpa [hk] using hd

/-- **Fixed divisors in binomial coordinates** (Pólya–Szegő, Problem 85). In a binomial ring,
an element divides every value of a finite binomial expansion iff it divides
each coefficient. -/
theorem forall_dvd_sum_mul_choose_iff_forall_dvd {R : Type*} [Ring R] [BinomialRing R]
    {s : Finset ℕ} {c : ℕ → R} {d : R} :
    (∀ x : R, d ∣ ∑ k ∈ s, c k * Ring.choose x k) ↔ ∀ k ∈ s, d ∣ c k := by
  refine ⟨fun h ↦ forall_dvd_sum_mul_natCast_choose_iff_forall_dvd.mp fun n ↦ ?_,
    fun h x ↦ dvd_sum fun k hk ↦ (h k hk).mul_right _⟩
  simpa only [Ring.choose_natCast] using h (n : R)

end TauCeti
