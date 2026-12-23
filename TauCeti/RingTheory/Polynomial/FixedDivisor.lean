/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Content
import TauCeti.Algebra.Group.ForwardDiff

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

* `Polynomial.exists_map_intCast_eq_factorial_smul_of_forall_eval_natCast`: multiplying an
  integer-valued polynomial by its degree factorial clears denominators.
* `TauCeti.forall_dvd_sum_mul_choose_iff_forall_dvd`: a common divisor of the values of an integral
  binomial expansion is exactly a common divisor of its coordinates.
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
  rw [← nsmul_eq_mul, ← AddMonoidAlgebra.coeff_smul_apply,
    factorial_smul_eq_sum_fwdDiff_iter_smul_descPochhammer f hf, finsetSum_coeff]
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
    dvd_factorial_mul_coeff_of_forall_le_dvd_eval f le_rfl hd i
  have h' := h.trans (Finset.gcd_mul_left' ..).dvd
  rwa [← content, hf.content_eq_one, mul_one] at h'

/-- **The fixed divisor of a primitive polynomial divides `(deg f)!`** (from Pólya–Szegő,
Part VIII, Problem 86, p. 129): an integer that divides all values at integers of a primitive
`f ∈ ℤ[X]` divides `(deg f)!`. -/
theorem IsPrimitive.dvd_factorial_of_forall_dvd_eval {f : ℤ[X]} (hf : f.IsPrimitive) {d : ℤ}
    (hd : ∀ n : ℤ, d ∣ f.eval n) : d ∣ (f.natDegree ! : ℤ) := by
  exact_mod_cast hf.dvd_factorial_of_forall_le_dvd_eval fun n _ ↦ hd n

/-- **Clearing denominators** (Pólya–Szegő, Problem 86). If a polynomial takes integer values
at natural numbers, multiplying by its degree factorial gives a polynomial over the integers.
In particular this applies to integer-valued rational polynomials. -/
theorem exists_map_intCast_eq_factorial_smul_of_forall_eval_natCast {R : Type*} [Ring R]
    (f : R[X]) (hf : ∀ n : ℕ, ∃ z : ℤ, f.eval (n : R) = z) :
    ∃ g : ℤ[X], g.map (Int.castRingHom R) = f.natDegree ! • f := by
  choose v hv using hf
  refine ⟨∑ k ∈ range (f.natDegree + 1),
    (f.natDegree ! / k !) • (Δ_[1]^[k] v 0 • descPochhammer ℤ k), ?_⟩
  rw [factorial_smul_eq_sum_fwdDiff_iter_smul_descPochhammer f le_rfl, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h : Δ_[1]^[k] (fun x ↦ f.eval x) 0 = (Δ_[1]^[k] v 0 : ℤ) := by
    simp [fwdDiff_iter_eq_sum_shift, hv, zsmul_eq_mul]
  simp only [h, nsmul_eq_mul, smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_natCast,
    map_C, Int.coe_castRingHom, descPochhammer_map]

end Polynomial

namespace TauCeti

/-- **Fixed divisors in binomial coordinates** (Pólya–Szegő, Problem 85). An integer divides
every value of a finite integral binomial expansion iff it divides each coefficient. -/
theorem forall_dvd_sum_mul_choose_iff_forall_dvd {s : Finset ℕ} {c : ℕ → ℤ} {d : ℤ} :
    (∀ n : ℤ, d ∣ ∑ k ∈ s, c k * Ring.choose n k) ↔ ∀ k ∈ s, d ∣ c k := by
  refine ⟨fun h k hk ↦ ?_, fun h n ↦ dvd_sum fun k hk ↦ (h k hk).mul_right _⟩
  let v : ℕ → ℤ := ∑ j ∈ s, c j • (fun n : ℕ ↦ (n.choose j : ℤ))
  have hv (n : ℕ) : d ∣ v n := by
    simpa [v, Finset.sum_apply, Ring.choose_natCast] using h n
  have hd : d ∣ Δ_[1]^[k] v 0 := by
    rw [fwdDiff_iter_eq_sum_shift]
    exact dvd_sum fun j _ ↦ by rw [zsmul_eq_mul]; exact (hv _).mul_left _
  simp only [v, fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul, Finset.sum_apply,
    Pi.smul_apply, fwdDiff_iter_choose_zero] at hd
  simpa [hk] using hd

end TauCeti
