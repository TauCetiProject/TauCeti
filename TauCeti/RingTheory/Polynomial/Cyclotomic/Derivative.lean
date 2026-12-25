/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Polynomial.Cyclotomic.Reflect

/-!
# Cyclotomic derivatives at roots of unity

Palindromicity determines how the derivative of a cyclotomic polynomial changes when the
primitive root at which it is evaluated is inverted
(`IsPrimitiveRoot.eval_derivative_cyclotomic_inv_mul_pow`).

In a domain, `Φₙ′(ζ)` at a primitive `n`-th root of unity `ζ` is the product of the differences
`ζ - η` over the other primitive `n`-th roots of unity `η`
(`IsPrimitiveRoot.eval_derivative_cyclotomic_eq_prod`).

At any root `ζ` of `Φₙ` in a commutative ring `R`, differentiating
`X ^ n - 1 = Φₙ * ∏_{d ∣ n, d < n} Φ_d` shows that `Φₙ′(ζ)` divides `n` in `R` with explicit
integral cofactor `ζ * ∏_{d ∈ n.properDivisors} Φ_d(ζ)`
(`Polynomial.IsRoot.eval_derivative_cyclotomic_mul_prod`,
`Polynomial.IsRoot.eval_derivative_cyclotomic_dvd`), without needing any domain, characteristic,
or different-ideal hypotheses. For a prime-power order `p ^ (k + 1)` the cofactor is
`(ζ ^ p ^ k - 1) * ζ` (`Polynomial.IsRoot.eval_derivative_cyclotomic_prime_pow_mul`).

## Main results

* `IsPrimitiveRoot.eval_derivative_cyclotomic_inv_mul_pow`: relation between `Φₙ′(ζ⁻¹)` and
  `Φₙ′(ζ)` for a primitive `n`-th root of unity (`n > 2`).
* `IsPrimitiveRoot.eval_derivative_cyclotomic_eq_prod`: `Φₙ′(ζ)` is the product of the `ζ - η`
  over the other primitive `n`-th roots of unity `η`.
* `Polynomial.IsRoot.eval_derivative_cyclotomic_mul_prod`: at a root `ζ` of `Φₙ`,
  `Φₙ′(ζ) * (ζ * ∏ d ∈ n.properDivisors, Φ_d(ζ)) = n`.
* `Polynomial.IsRoot.eval_derivative_cyclotomic_dvd`: at a root `ζ` of `Φₙ`, `Φₙ′(ζ) ∣ n`.
* `Polynomial.IsRoot.eval_derivative_cyclotomic_prime_pow_mul`: for a prime `p` and a root `ζ`
  of `Φ_{p^(k+1)}`, `Φ_{p^(k+1)}′(ζ) * ((ζ ^ p ^ k - 1) * ζ) = p ^ (k + 1)`.

## Provenance

`Polynomial.IsRoot.eval_derivative_cyclotomic_mul_prod` and
`Polynomial.IsRoot.eval_derivative_cyclotomic_dvd` are due to `sqrt-of-2` (Apache 2.0 license).
The divisibility target and differentiation argument
are adapted from `New.Parameters.relDifferent_spec` and
`New.Parameters.eval_derivative_cyclotomic_dvd_q₁` in
`grh/src/New/Derivatives/Field/PrimeDecomposition.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
using Mathlib's `Polynomial.eq_cyclotomic_iff` for the explicit cofactor.
-/

public section

open Polynomial

namespace IsPrimitiveRoot

/-- For an order `n > 2`, the derivative of `Φₙ` at the inverse primitive root is minus the
original derivative times the inverse of `ζ ^ (φ(n) - 2)`. -/
theorem eval_derivative_cyclotomic_inv_mul_pow {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) n) (hn : 2 < n) :
    (cyclotomic n R).derivative.eval (↑ζ⁻¹ : R) * (ζ : R) ^ (n.totient - 2) =
      -(cyclotomic n R).derivative.eval (ζ : R) := by
  have hn0 : 0 < n := by omega
  have hφ : 2 ≤ n.totient := by
    obtain ⟨m, hm⟩ := Nat.totient_even hn
    have := Nat.totient_pos.mpr hn0
    omega
  have hdeg : (n.totient - 2) + 1 + 1 = n.totient := by omega
  have h := eval_derivative_reflect_mul_pow (cyclotomic n R) (k := n.totient - 2 + 1)
    (by simp [natDegree_cyclotomic, hdeg]) ζ (hζ.isRoot_cyclotomic hn0)
  rw [hdeg, reflect_cyclotomic (by omega)] at h
  apply ζ.isUnit.mul_left_cancel
  simpa only [pow_succ, neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using h

/-- The derivative of `Φₙ` at a primitive `n`-th root of unity `ζ` in a domain is the product of
the differences `ζ - η` over the other primitive `n`-th roots of unity `η`. -/
theorem eval_derivative_cyclotomic_eq_prod {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} [NeZero n] {ζ : R} (hζ : IsPrimitiveRoot ζ n) :
    (cyclotomic n R).derivative.eval ζ = ∏ η ∈ (primitiveRoots n R).erase ζ, (ζ - η) := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Finset.prod_eq_multiset_prod,
    eval_multiset_prod_X_sub_C_derivative ((mem_primitiveRoots (NeZero.pos n)).2 hζ),
    Finset.prod_eq_multiset_prod, Finset.erase_val]

end IsPrimitiveRoot

namespace Polynomial.IsRoot

variable {R : Type*} [CommRing R] {n : ℕ} {ζ : R}

/-- At a root of `Φₙ`, the product of `Φₙ′(ζ)`, `ζ`, and `Φ_d(ζ)` over the proper divisors
`d` of `n` is `n`. This holds even in residue characteristic dividing `n`. -/
theorem eval_derivative_cyclotomic_mul_prod (hζ : (cyclotomic n R).IsRoot ζ) :
    (cyclotomic n R).derivative.eval ζ *
      (ζ * ∏ d ∈ n.properDivisors, (cyclotomic d R).eval ζ) = (n : R) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  have hfac := (eq_cyclotomic_iff hn (cyclotomic n R)).mp rfl
  have hpow : ζ ^ n = 1 := by
    simpa [IsRoot.def, sub_eq_zero] using
      isRoot_of_unity_of_root_cyclotomic (Nat.mem_divisors_self n hn.ne') hζ
  have hder : (cyclotomic n R).derivative.eval ζ *
      (∏ d ∈ n.properDivisors, (cyclotomic d R).eval ζ) = (n : R) * ζ ^ (n - 1) := by
    simpa [derivative_X_pow, eval_prod, hζ.eq_zero] using
      congrArg (fun p : R[X] ↦ p.derivative.eval ζ) hfac
  calc
    _ = ((cyclotomic n R).derivative.eval ζ *
          (∏ d ∈ n.properDivisors, (cyclotomic d R).eval ζ)) * ζ := by ac_rfl
    _ = (n : R) * ζ ^ n := by rw [hder, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    _ = n := by simp [hpow]

/-- The value of `Φₙ′` at a root of `Φₙ` divides the level in the coefficient ring. -/
theorem eval_derivative_cyclotomic_dvd (hζ : (cyclotomic n R).IsRoot ζ) :
    (cyclotomic n R).derivative.eval ζ ∣ (n : R) :=
  ⟨_, hζ.eval_derivative_cyclotomic_mul_prod.symm⟩

/-- At a root `ζ` of `Φ_{p^(k+1)}` for a prime `p`, the product of `Φ_{p^(k+1)}′(ζ)` with
`ζ ^ p ^ k - 1` and `ζ` is `p ^ (k + 1)`. This is the prime-power case of
`Polynomial.IsRoot.eval_derivative_cyclotomic_mul_prod`. -/
theorem eval_derivative_cyclotomic_prime_pow_mul {p k : ℕ} [hp : Fact p.Prime]
    (hζ : (cyclotomic (p ^ (k + 1)) R).IsRoot ζ) :
    (cyclotomic (p ^ (k + 1)) R).derivative.eval ζ * ((ζ ^ p ^ k - 1) * ζ) =
      (p : R) ^ (k + 1) := by
  have h := hζ.eval_derivative_cyclotomic_mul_prod
  rw [Nat.properDivisors_prime_pow hp.out, ← Nat.divisors_prime_pow hp.out, ← eval_prod,
    prod_cyclotomic_eq_X_pow_sub_one (pow_pos hp.out.pos k)] at h
  simpa [mul_comm ζ] using h

end Polynomial.IsRoot
