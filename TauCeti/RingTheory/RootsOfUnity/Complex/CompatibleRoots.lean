/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.CompatibleRoots
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp

/-!
# Compatible complex roots of unity

The complex numbers `ζ_m = exp(2πi Σ_{p ∣ m} p ^ (-v_p(m)))`, where `p` runs over the primes
dividing `m` and `v_p` is the `p`-adic valuation, form a compatible system of primitive roots of
unity (`TauCeti.IsCompatiblePrimitiveRoots`): `ζ_m` is a primitive `m`-th root of unity,
`ζ_(a b) = ζ_a ζ_b` for coprime `a` and `b`, and `ζ_(p ^ (k + 1)) ^ p = ζ_(p ^ k)`. Thus
`ζ_m` is the product of the roots `exp(2πi / p ^ v_p(m))` over the prime-power parts of `m`, and for
`m ∣ n ≠ 0` it is the power of `ζ_n` by the transition exponent
`TauCeti.cyclotomicTransitionExponent m n`.

These are not the roots `exp(2πi / m)`, which are not compatible: `ζ_6 = ζ_2 ζ_3 = exp(5πi / 3)`.

## Main definitions

* `TauCeti.complexCompatibleRoot`: the family `m ↦ ζ_m`.

## Main results

* `TauCeti.complexCompatibleRoot_eq_exp`: `ζ_m = exp(2πi Σ_{p ∣ m} p ^ (-v_p(m)))`.
* `TauCeti.isCompatiblePrimitiveRoots_complexCompatibleRoot`: the roots `ζ_m` form a compatible
  system of primitive roots of unity.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.3, pp. 5–6.
-/

public section

open Complex Real

namespace TauCeti

/-- The compatible complex roots of unity: `complexCompatibleRoot m` is the product, over the prime
factors `p` of `m`, of `exp(2πi / p ^ v_p(m))`. -/
noncomputable def complexCompatibleRoot (m : ℕ) : ℂ :=
  m.factorization.prod fun p k ↦ exp (2 * π * I / ↑(p ^ k))

/-- `complexCompatibleRoot m` is the product of `exp(2πi / p ^ v_p(m))` over the prime factors `p`
of `m`. -/
theorem complexCompatibleRoot_eq_prod (m : ℕ) :
    complexCompatibleRoot m = ∏ p ∈ m.primeFactors, exp (2 * π * I / ↑(p ^ m.factorization p)) := by
  rw [complexCompatibleRoot, Nat.prod_factorization_eq_prod_primeFactors]

/-- `complexCompatibleRoot m = exp(2πi Σ_{p ∣ m} p ^ (-v_p(m)))`. -/
theorem complexCompatibleRoot_eq_exp (m : ℕ) :
    complexCompatibleRoot m =
      exp (2 * π * I * ∑ p ∈ m.primeFactors, ((p : ℂ) ^ m.factorization p)⁻¹) := by
  rw [complexCompatibleRoot_eq_prod, Finset.mul_sum, Complex.exp_sum]
  simp [div_eq_mul_inv]

/-- The compatible root of order `1` is `1`. -/
@[simp] theorem complexCompatibleRoot_one : complexCompatibleRoot 1 = 1 := by
  simp [complexCompatibleRoot]

/-- The compatible root of a prime-power order `p ^ k` is `exp(2πi / p ^ k)`. -/
theorem complexCompatibleRoot_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    complexCompatibleRoot (p ^ k) = exp (2 * π * I / ↑(p ^ k)) := by
  rw [complexCompatibleRoot, hp.factorization_pow, Finsupp.prod_single_index (by simp)]

/-- Compatible roots of coprime orders multiply to the compatible root of the product order. -/
theorem complexCompatibleRoot_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    complexCompatibleRoot (a * b) = complexCompatibleRoot a * complexCompatibleRoot b := by
  unfold complexCompatibleRoot
  rw [Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]

/-- The `p`-th power of the compatible root of order `p ^ (k + 1)` is the compatible root of order
`p ^ k`. -/
theorem complexCompatibleRoot_prime_pow_succ_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    complexCompatibleRoot (p ^ (k + 1)) ^ p = complexCompatibleRoot (p ^ k) := by
  have hk : k ≤ k + 1 := Nat.le_add_right k 1
  rw [complexCompatibleRoot_prime_pow hp, complexCompatibleRoot_prime_pow hp,
    ← exp_two_pi_I_div_pow_div (pow_ne_zero (k + 1) hp.ne_zero) (pow_dvd_pow p hk),
    Nat.pow_div hk hp.pos, Nat.add_sub_cancel_left, pow_one]

/-- The compatible complex roots of unity form a compatible system of primitive roots of unity. -/
theorem isCompatiblePrimitiveRoots_complexCompatibleRoot :
    IsCompatiblePrimitiveRoots complexCompatibleRoot :=
  .of_prime_pow (fun _ _ h ↦ complexCompatibleRoot_mul_of_coprime h)
    (fun p hp ↦ by
      have h := complexCompatibleRoot_prime_pow hp 1
      rw [pow_one] at h
      rw [h]
      exact Complex.isPrimitiveRoot_exp p hp.ne_zero)
    (fun _ hp k ↦ complexCompatibleRoot_prime_pow_succ_pow hp k)

/-- The compatible root of order `m ≠ 0` is a primitive `m`-th root of unity. -/
theorem isPrimitiveRoot_complexCompatibleRoot {m : ℕ} (hm : m ≠ 0) :
    IsPrimitiveRoot (complexCompatibleRoot m) m :=
  isCompatiblePrimitiveRoots_complexCompatibleRoot.isPrimitiveRoot hm

end TauCeti
