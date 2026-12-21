/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# The coordinate algebra of the Kashaev–Mangazeev–Stroganov hypersurface

For `n : ℕ` the cyclic quantum dilogarithm identity of Kashaev, Mangazeev and Stroganov lives on
the hypersurface `(1 - yⁿ) zⁿ = 1 - xⁿ`, cut out of affine three-space by

`xⁿ - 1 + zⁿ - yⁿ zⁿ`.

This file defines that polynomial over any commutative ring, with the variables `x, y, z` the
variables `X 0, X 1, X 2` of `MvPolynomial (Fin 3) R`. Viewed as a polynomial in `x` over
`R[y, z]` it is the monic `xⁿ - (1 - zⁿ + yⁿ zⁿ)`. Over a domain in which `n ≠ 0` it is
irreducible. Over a unique factorization domain, such as a field in which `n` is invertible, it is
therefore prime, and the coordinate algebra `D[x, y, z] ⧸ (xⁿ - 1 + zⁿ - yⁿ zⁿ)` is a domain.

Irreducibility is checked after the specialization `y = 0`, which preserves the monic
`x`-degree: over `D[z]` the polynomial `xⁿ - (1 - zⁿ)` is Eisenstein at the prime `z - 1`,
because `1 - zⁿ` vanishes simply at `z = 1` when `n ≠ 0` in `D`. The hypothesis cannot be
dropped: when the characteristic `p` of a field `k` divides `n = p m`, the polynomial is the
`p`-th power of `xᵐ - 1 + zᵐ - yᵐ zᵐ` and the coordinate algebra is not reduced.

The domain property is the algebraic half of the density argument that turns an identity proved
on an analytic neighbourhood of one point of the complex hypersurface into an identity in the
coordinate algebra.

## Main definitions

* `TauCeti.kmsRelation R n`: the polynomial `xⁿ - 1 + zⁿ - yⁿ zⁿ` in `MvPolynomial (Fin 3) R`.

## Main results

* `TauCeti.eval_kmsRelation_eq_zero_iff`: a point lies on the hypersurface exactly when
  `(1 - yⁿ) zⁿ = 1 - xⁿ`.
* `TauCeti.finSuccEquiv_kmsRelation`, `TauCeti.monic_finSuccEquiv_kmsRelation`: the relation is
  the monic `xⁿ - (1 - zⁿ + yⁿ zⁿ)` in `x` over `R[y, z]`.
* `TauCeti.irreducible_kmsRelation`: irreducibility over a domain in which `n ≠ 0`.
* `TauCeti.prime_kmsRelation`, `TauCeti.isDomain_quotient_span_kmsRelation`: primality, and the
  coordinate algebra is a domain, over a unique factorization domain in which `n ≠ 0`.

## References

* R. M. Kashaev, V. V. Mangazeev and Yu. G. Stroganov, *Star-square and tetrahedron equations in
  the Baxter–Bazhanov model*, Internat. J. Modern Phys. A 8 (1993), 1399–1409.
* S. Garoufalidis and D. Zagier, *Knots, perturbative series and quantum modularity*, SIGMA 20
  (2024), Appendix A.
-/

public section

namespace TauCeti

section Eisenstein

open Polynomial

/-- Over `D[z]`, the polynomial `xⁿ - (1 - zⁿ)` is irreducible when `n ≠ 0` in the domain `D`: it
is Eisenstein at `z - 1`, since `1 - zⁿ` has a simple zero at `z = 1`. -/
private theorem irreducible_X_pow_sub_C_one_sub_X_pow {D : Type*} [CommRing D] [IsDomain D]
    {n : ℕ} (hn : (n : D) ≠ 0) : Irreducible (X ^ n - C (1 - X ^ n) : D[X][X]) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hmon : (X ^ n - C (1 - X ^ n) : D[X][X]).Monic := monic_X_pow_sub_C _ hn0.ne'
  have hdeg : (X ^ n - C (1 - X ^ n) : D[X][X]).degree = n := degree_X_pow_sub_C hn0 _
  set P : Ideal D[X] := Ideal.span {X - C 1}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero 1)).mpr (prime_X_sub_C 1)
  have hmem : (1 - X ^ n : D[X]) ∈ P := by
    rw [Ideal.mem_span_singleton, ← dvd_neg, neg_sub, C_1]
    simpa using sub_dvd_pow_sub_pow (X : D[X]) 1 n
  refine irreducible_of_eisenstein_criterion hP ?_ (fun m hm ↦ ?_) ?_ ?_ hmon.isPrimitive
  · rw [hmon.leadingCoeff]
    exact fun h ↦ hP.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  · rw [hdeg, Nat.cast_lt] at hm
    simp only [coeff_sub, coeff_X_pow, coeff_C, hm.ne, ite_false, zero_sub, Ideal.neg_mem_iff]
    split_ifs
    · exact hmem
    · exact P.zero_mem
  · rw [hdeg]
    exact_mod_cast hn0
  · simp only [coeff_sub, coeff_X_pow, hn0.ne, ite_false, coeff_C_zero, zero_sub,
      Ideal.neg_mem_iff]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    -- A double zero of `1 - zⁿ` at `z = 1` would make its derivative `-n zⁿ⁻¹` vanish there.
    rintro ⟨h, hh⟩
    have := congrArg (fun p : D[X] ↦ (derivative p).eval 1) hh
    simp [derivative_mul, derivative_pow, hn] at this

end Eisenstein

open MvPolynomial

variable (R : Type*) [CommRing R]

/-- The polynomial `xⁿ - 1 + zⁿ - yⁿ zⁿ` cutting out the Kashaev–Mangazeev–Stroganov hypersurface
`(1 - yⁿ) zⁿ = 1 - xⁿ`, in the variables `x = X 0`, `y = X 1`, `z = X 2`. -/
noncomputable def kmsRelation (n : ℕ) : MvPolynomial (Fin 3) R :=
  X 0 ^ n - 1 + X 2 ^ n - X 1 ^ n * X 2 ^ n

variable {R}

@[simp]
theorem eval_kmsRelation (n : ℕ) (v : Fin 3 → R) :
    eval v (kmsRelation R n) = v 0 ^ n - 1 + v 2 ^ n - v 1 ^ n * v 2 ^ n := by
  simp [kmsRelation]

/-- A point lies on the hypersurface exactly when `(1 - yⁿ) zⁿ = 1 - xⁿ`. -/
theorem eval_kmsRelation_eq_zero_iff (n : ℕ) (v : Fin 3 → R) :
    eval v (kmsRelation R n) = 0 ↔ (1 - v 1 ^ n) * v 2 ^ n = 1 - v 0 ^ n := by
  rw [eval_kmsRelation]
  constructor <;> intro h <;> linear_combination h

@[simp]
theorem kmsRelation_zero : kmsRelation R 0 = 0 := by
  simp [kmsRelation]

/-- The relation is defined over `ℤ`: coefficient maps carry it to the relation. -/
@[simp]
theorem map_kmsRelation {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    map f (kmsRelation R n) = kmsRelation S n := by
  simp [kmsRelation]

/-- As a polynomial in `x = X 0` over `R[y, z]`, the relation is `xⁿ - (1 - zⁿ + yⁿ zⁿ)`, where
`y, z` are now the variables `X 0, X 1` of `MvPolynomial (Fin 2) R`. -/
theorem finSuccEquiv_kmsRelation (n : ℕ) :
    finSuccEquiv R 2 (kmsRelation R n) =
      Polynomial.X ^ n - Polynomial.C (1 - X 1 ^ n + X 0 ^ n * X 1 ^ n) := by
  rw [kmsRelation, ← Fin.succ_zero_eq_one, ← Fin.succ_one_eq_two]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, finSuccEquiv_X_zero,
    finSuccEquiv_X_succ]
  ring

/-- For `n > 0` the relation is monic of degree `n` in `x = X 0` over `R[y, z]`. -/
theorem monic_finSuccEquiv_kmsRelation {n : ℕ} (hn : 0 < n) :
    (finSuccEquiv R 2 (kmsRelation R n)).Monic := by
  rw [finSuccEquiv_kmsRelation]
  exact Polynomial.monic_X_pow_sub_C _ hn.ne'

section Domain

variable {D : Type*} [CommRing D] [IsDomain D] {n : ℕ}

/-- Over a domain in which `n ≠ 0`, the polynomial `xⁿ - 1 + zⁿ - yⁿ zⁿ` is irreducible. -/
theorem irreducible_kmsRelation (hn : (n : D) ≠ 0) : Irreducible (kmsRelation D n) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [← MulEquiv.irreducible_iff (finSuccEquiv D 2).toMulEquiv]
  let φ : MvPolynomial (Fin 2) D →+* Polynomial D := (aeval ![0, Polynomial.X]).toRingHom
  refine (monic_finSuccEquiv_kmsRelation hn0).irreducible_of_irreducible_map φ _ ?_
  convert irreducible_X_pow_sub_C_one_sub_X_pow hn using 1
  simp [finSuccEquiv_kmsRelation, φ, zero_pow hn0.ne', Polynomial.C_sub]

variable [UniqueFactorizationMonoid D]

/-- Over a unique factorization domain in which `n ≠ 0`, for instance a field in which `n` is
invertible, the polynomial `xⁿ - 1 + zⁿ - yⁿ zⁿ` is prime. -/
theorem prime_kmsRelation (hn : (n : D) ≠ 0) : Prime (kmsRelation D n) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_kmsRelation hn)

/-- Over a unique factorization domain in which `n ≠ 0`, for instance a field in which `n` is
invertible, the coordinate algebra `D[x, y, z] ⧸ (xⁿ - 1 + zⁿ - yⁿ zⁿ)` of the hypersurface is a
domain. -/
theorem isDomain_quotient_span_kmsRelation (hn : (n : D) ≠ 0) :
    IsDomain (MvPolynomial (Fin 3) D ⧸ Ideal.span {kmsRelation D n}) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime (prime_kmsRelation hn).ne_zero).mpr (prime_kmsRelation hn))

end Domain

end TauCeti
