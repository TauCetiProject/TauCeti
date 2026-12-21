/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# The coordinate algebra of the Kashaev–Mangazeev–Stroganov hypersurface

For `n : ℕ` the cyclic quantum dilogarithm identity of Kashaev, Mangazeev and Stroganov lives on
the hypersurface `(1 - yⁿ) zⁿ = 1 - xⁿ`, cut out of affine three-space by

`xⁿ - 1 + zⁿ - yⁿ zⁿ`.

This file defines that polynomial over any commutative ring, with the variables `x, y, z` the
variables `X 0, X 1, X 2` of `MvPolynomial (Fin 3) R`. Viewed as a polynomial in `x` over
`R[y, z]` it is `xⁿ - (1 - zⁿ + yⁿ zⁿ)`, which is monic for `n > 0`. Over a domain `D` in which
`n ≠ 0` it is irreducible and prime, and the coordinate algebra
`D[x, y, z] ⧸ (xⁿ - 1 + zⁿ - yⁿ zⁿ)` is a domain.

Irreducibility is checked after the specialization `y = 0`, which preserves the monic
`x`-degree: over `D[z]` the polynomial `xⁿ - (1 - zⁿ)` is Eisenstein at the prime `z - 1`,
because `1 - zⁿ` vanishes simply at `z = 1` when `n ≠ 0` in `D`. Primality follows over the
fraction field of `D`, a unique factorization domain, and descends to `D` because the relation is
monic in `x`. The hypothesis cannot be dropped: when the characteristic `p` of a field `k` divides
`n = p m` with `m > 0`, the polynomial is the `p`-th power of `xᵐ - 1 + zᵐ - yᵐ zᵐ` and the
coordinate algebra is not reduced.

The domain property is the algebraic half of the density argument that turns an identity proved
on an analytic neighbourhood of one point of the complex hypersurface into an identity in the
coordinate algebra.

## Main definitions

* `TauCeti.kmsRelation R n`: the polynomial `xⁿ - 1 + zⁿ - yⁿ zⁿ` in `MvPolynomial (Fin 3) R`.

## Main results

* `TauCeti.eval_kmsRelation_eq_zero_iff`: a point lies on the hypersurface exactly when
  `(1 - yⁿ) zⁿ = 1 - xⁿ`.
* `TauCeti.finSuccEquiv_kmsRelation`, `TauCeti.monic_finSuccEquiv_kmsRelation`: the relation is
  `xⁿ - (1 - zⁿ + yⁿ zⁿ)` in `x` over `R[y, z]`, monic for `n > 0`.
* `TauCeti.irreducible_kmsRelation`: irreducibility over a domain in which `n ≠ 0`.
* `TauCeti.prime_kmsRelation`, `TauCeti.isDomain_quotient_span_kmsRelation`: primality, and the
  coordinate algebra is a domain, over a domain in which `n ≠ 0`.

## References

* R. M. Kashaev, V. V. Mangazeev and Yu. G. Stroganov, *Star-square and tetrahedron equations in
  the Baxter–Bazhanov model*, Internat. J. Modern Phys. A 8 (1993), 1399–1409.
* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238, Appendix A: the generic-locus argument following (56), p. 236.
-/

public section

namespace TauCeti

open MvPolynomial

variable (R : Type*) [CommRing R]

/-- The polynomial `xⁿ - 1 + zⁿ - yⁿ zⁿ` cutting out the Kashaev–Mangazeev–Stroganov hypersurface
`(1 - yⁿ) zⁿ = 1 - xⁿ`, in the variables `x = X 0`, `y = X 1`, `z = X 2`. -/
noncomputable def kmsRelation (n : ℕ) : MvPolynomial (Fin 3) R :=
  X 0 ^ n - 1 + X 2 ^ n - X 1 ^ n * X 2 ^ n

variable {R}

/-- The defining formula of `TauCeti.kmsRelation`. -/
theorem kmsRelation_def (n : ℕ) :
    kmsRelation R n = X 0 ^ n - 1 + X 2 ^ n - X 1 ^ n * X 2 ^ n := by
  rw [kmsRelation]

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

/-- For `n > 0` the relation is monic in `x = X 0` over `R[y, z]`. -/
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

/-- Over a domain in which `n ≠ 0`, the polynomial `xⁿ - 1 + zⁿ - yⁿ zⁿ` is prime. It is prime
over the fraction field, a unique factorization domain, and divisibility by it descends because it
is monic in `x`. -/
theorem prime_kmsRelation (hn : (n : D) ≠ 0) : Prime (kmsRelation D n) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hinj := IsFractionRing.injective D (FractionRing D)
  have hK : Prime (kmsRelation (FractionRing D) n) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp <| irreducible_kmsRelation <| by
      rw [← map_natCast (algebraMap D (FractionRing D))]
      exact (map_ne_zero_iff _ hinj).mpr hn
  have hmap : map (algebraMap D (FractionRing D)) (kmsRelation D n) =
      kmsRelation (FractionRing D) n := map_kmsRelation _ n
  have hdvd {g : MvPolynomial (Fin 3) D}
      (h : kmsRelation (FractionRing D) n ∣ map (algebraMap D (FractionRing D)) g) :
      kmsRelation D n ∣ g := by
    rwa [← hmap, ← map_dvd_iff (finSuccEquiv (FractionRing D) 2), finSuccEquiv_map,
      finSuccEquiv_map,
      Polynomial.map_dvd_map _ (map_injective _ hinj) (monic_finSuccEquiv_kmsRelation hn0),
      map_dvd_iff (finSuccEquiv D 2)] at h
  refine ⟨fun h ↦ hK.ne_zero (by rw [← hmap, h, map_zero]),
    fun h ↦ hK.not_isUnit (hmap ▸ h.map _), fun a b hab ↦ (hK.dvd_or_dvd ?_).imp hdvd hdvd⟩
  rw [← map_mul, ← hmap]
  exact map_dvd _ hab

/-- Over a domain in which `n ≠ 0`, the coordinate algebra `D[x, y, z] ⧸ (xⁿ - 1 + zⁿ - yⁿ zⁿ)` of
the hypersurface is a domain. -/
theorem isDomain_quotient_span_kmsRelation (hn : (n : D) ≠ 0) :
    IsDomain (MvPolynomial (Fin 3) D ⧸ Ideal.span {kmsRelation D n}) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime (prime_kmsRelation hn).ne_zero).mpr (prime_kmsRelation hn))

end Domain

end TauCeti
