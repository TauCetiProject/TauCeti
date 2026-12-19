/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Polynomial.BigOperators

/-!
# Monic `n`-th roots of polynomials

Let `q` be a monic polynomial over a commutative ring `S` and `n` a natural number. This file shows
that the coefficients of `q` are determined by those of `q ^ n` whenever `n` can be cancelled, and
that they can be computed from them using only ring operations and division by `n`.

The basic identity (`Polynomial.Monic.coeff_pow_sub_pow`) compares two monic polynomials `p` and
`q` of the same degree `g`. Writing `p ^ n - q ^ n = (∑_{i < n} p ^ i q ^ (n - 1 - i)) (p - q)`,
the sum has degree at most `(n - 1) g` with coefficient `n` there, so `p ^ n - q ^ n` has
coefficient `n · c` in degree `(n - 1) g + d`, where `c` and `d` are the leading coefficient and the
degree of `p - q`. Two consequences follow.

* **Uniqueness** (`Polynomial.Monic.eq_of_pow_eq_pow`): if `n` is a non-zero-divisor of `S`, two
  monic polynomials with the same `n`-th power are equal.
* **Descent along ring maps** (`Polynomial.Monic.mem_lifts_of_pow_mem_lifts`): if `f : R →+* S` and
  `n` is a unit of `R`, a monic `q` whose `n`-th power has coefficients in the image of `f` has
  itself coefficients in the image of `f`. The proof corrects a monic lift of the leading part of
  `q`, one coefficient at a time from the top, starting from `X ^ g`.

Combined with Gauss's lemma for integrally closed domains, this gives integral monic roots
(`Polynomial.Monic.exists_monic_map_eq_of_map_eq_pow`): let `R` be an integrally closed domain with
fraction field `K`, and `L` a nonzero `K`-algebra in which `n` is nonzero. If a monic
`p ∈ R[X]` becomes the `n`-th power of a monic `q ∈ L[X]`, then `q` comes from a monic polynomial
over `R` whose `n`-th power is `p`. For instance, a monic integer polynomial that is the square of
a monic polynomial over `ℚ_ℓ`, or over any field of characteristic zero, is the square of a monic
integer polynomial.

Both hypotheses are needed. In characteristic two, `(X + t) ^ 2 = X ^ 2 + t ^ 2` lies in `K[X]` for
`K = 𝔽₂(t²) ⊆ L = 𝔽₂(t)`, but `X + t` does not. Over the non-integrally closed order `ℤ[2i]`,
`(X + i) ^ 2 = X ^ 2 + 2i X - 1` has coefficients in `ℤ[2i]` while `X + i` does not.

This is the descent step used for the Matsusaka–Morikawa endomorphism `α` of an abelian variety:
the characteristic polynomial of `α` is a monic integer polynomial whose square root, found on the
`ℓ`-adic Tate module, is monic over `ℚ_ℓ`; the root therefore has integer coefficients, and is
unique.

## Main results

* `Polynomial.Monic.coeff_pow_sub_pow`: the coefficient of `p ^ n - q ^ n` in degree
  `(n - 1) g + deg (p - q)` is `n` times the leading coefficient of `p - q`.
* `Polynomial.Monic.eq_of_pow_eq_pow`: monic `n`-th roots are unique when `n` is a
  non-zero-divisor.
* `Polynomial.Monic.mem_lifts_of_pow_mem_lifts`: monic `n`-th roots descend along ring maps when
  `n` is a unit of the source.
* `Polynomial.Monic.exists_monic_map_eq_of_map_eq_pow`: monic `n`-th roots of monic polynomials over
  an integrally closed domain have coefficients in that domain.

## References

* M. Caro and H. Pasten, *A Chabauty–Coleman bound for surfaces*, Lemma 5.2 and its proof.
-/

public section

open Finset

namespace Polynomial

section Uniqueness

variable {S : Type*} [CommRing S]

/-- Let `p` and `q` be monic polynomials of the same degree `g`. Then `p ^ n - q ^ n` has
coefficient `n · c` in degree `(n - 1) g + d`, where `c` and `d` are the leading coefficient and
the degree of `p - q`. -/
theorem Monic.coeff_pow_sub_pow {p q : S[X]} (hp : p.Monic) (hq : q.Monic)
    (hpq : p.natDegree = q.natDegree) (n : ℕ) :
    (p ^ n - q ^ n).coeff ((n - 1) * p.natDegree + (p - q).natDegree) =
      n * (p - q).leadingCoeff := by
  rw [← geom_sum₂_mul, coeff_mul_add_eq_of_natDegree_le (natDegree_geom_sum₂_le hp hq hpq n) le_rfl,
    coeff_geom_sum₂ hp hq hpq n, Polynomial.coeff_natDegree]

/-- **Monic `n`-th roots are unique** when `n` is a non-zero-divisor: two monic polynomials with
the same `n`-th power are equal. -/
theorem Monic.eq_of_pow_eq_pow {p q : S[X]} (hp : p.Monic) (hq : q.Monic) {n : ℕ}
    (hn : (n : S) ∈ nonZeroDivisors S) (h : p ^ n = q ^ n) : p = q := by
  nontriviality S
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact zero_notMem_nonZeroDivisors (by simpa using hn)
  have hpq : p.natDegree = q.natDegree := by
    have := congrArg natDegree h
    rwa [hp.natDegree_pow, hq.natDegree_pow, Nat.mul_right_inj hn0] at this
  have hc := hp.coeff_pow_sub_pow hq hpq n
  rw [h, sub_self, coeff_zero, eq_comm, mul_left_mem_nonZeroDivisors_eq_zero_iff hn,
    leadingCoeff_eq_zero, sub_eq_zero] at hc
  exact hc

end Uniqueness

section Lifts

variable {R S : Type*} [Ring R] [CommRing S] {f : R →+* S}

/-- **Monic `n`-th roots descend along ring maps.** Let `f : R →+* S` and let `n` be a unit of `R`.
If `q` is a monic polynomial over `S` whose `n`-th power has coefficients in the image of `f`,
then so has `q`. -/
theorem Monic.mem_lifts_of_pow_mem_lifts {n : ℕ} (hn : IsUnit (n : R)) {q : S[X]} (hq : q.Monic)
    (hqn : q ^ n ∈ lifts f) : q ∈ lifts f := by
  nontriviality S
  -- Lift `q` from the top down: starting from `X ^ g`, a monic lift `r` of the same degree as `q`
  -- is corrected by `c X ^ d`, where `c` and `d` are the leading coefficient and the degree of
  -- `q - r`. The coefficient `n c` of `q ^ n - r ^ n` lies in the image of `f`, hence so does `c`.
  have key (d : ℕ) : ∀ r : S[X], r.Monic → r ∈ lifts f → r.natDegree = q.natDegree →
      (q - r).natDegree = d → q ∈ lifts f := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro r hr hrl hrq hd
    by_cases hqr : q - r = 0
    · rwa [sub_eq_zero.1 hqr]
    set c := (q - r).leadingCoeff with hc
    have hc0 : c ≠ 0 := leadingCoeff_ne_zero.2 hqr
    -- The leading coefficient `c` of `q - r` lies in the image of `f`.
    have hcf : c ∈ Set.range f := by
      have hsub : q ^ n - r ^ n ∈ lifts f := by
        rw [lifts_iff_liftsRing] at hqn hrl ⊢
        exact sub_mem hqn (pow_mem hrl n)
      obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).1 hsub ((n - 1) * q.natDegree + d)
      rw [← hd, hq.coeff_pow_sub_pow hr hrq.symm n] at ha
      obtain ⟨u, hu⟩ := hn
      refine ⟨↑u⁻¹ * a, ?_⟩
      rw [map_mul, ha, ← mul_assoc, ← map_natCast f n, ← hu, ← map_mul, Units.inv_mul, map_one,
        one_mul]
    -- `q - r` has degree less than `q`, so adding `c X ^ d` to `r` keeps it monic.
    have hdeg : (q - r).degree < r.degree := by
      have hqr' : q.degree = r.degree := by
        rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hr.ne_zero, hrq]
      exact (degree_sub_lt_left hqr' hq.ne_zero
        (by rw [hq.leadingCoeff, hr.leadingCoeff])).trans_eq hqr'
    have hmono : (C c * X ^ d).degree < r.degree := by
      rwa [degree_C_mul_X_pow d hc0, ← hd, ← degree_eq_natDegree hqr]
    have hr' : (r + C c * X ^ d).Monic := hr.add_of_left hmono
    have hrl' : r + C c * X ^ d ∈ lifts f :=
      add_mem hrl (mul_mem (C'_mem_lifts hcf) (X_pow_mem_lifts f d))
    have hrq' : (r + C c * X ^ d).natDegree = q.natDegree := by
      rw [natDegree_add_eq_left_of_degree_lt hmono, hrq]
    by_cases hqr' : q - (r + C c * X ^ d) = 0
    · rwa [sub_eq_zero.1 hqr']
    refine ih _ ?_ _ hr' hrl' hrq' rfl
    have hlt : (q - (r + C c * X ^ d)).degree < (q - r).degree := by
      rw [← sub_sub]
      refine degree_sub_lt_left ?_ hqr ?_
      · rw [degree_C_mul_X_pow d hc0, degree_eq_natDegree hqr, hd]
      · rw [leadingCoeff_C_mul_X_pow]
    exact (natDegree_lt_natDegree hqr' hlt).trans_eq hd
  exact key _ (X ^ q.natDegree) (monic_X_pow _) (X_pow_mem_lifts f _) (natDegree_X_pow _) rfl

end Lifts

section IntegrallyClosed

variable {R K L : Type*} [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing L] [Nontrivial L] [Algebra R L] [Algebra K L]
  [IsScalarTower R K L]

/-- **Integral monic `n`-th roots.** Let `R` be an integrally closed ring with fraction field
`K`, `L` a nonzero `K`-algebra, and `n` a natural number which is nonzero in `K`. If a monic
polynomial `p` over `R` is the `n`-th power of a monic polynomial `q` over `L`, then `q` is the
image of a monic polynomial over `R` whose `n`-th power is `p`.

For `R = ℤ` and `K = ℚ`, this says that a monic integer polynomial which is the `n`-th power of a
monic polynomial over a field of characteristic zero, such as `ℚ_ℓ`, is the `n`-th power of a monic
integer polynomial. -/
theorem Monic.exists_monic_map_eq_of_map_eq_pow {p : R[X]} (hp : p.Monic) {q : L[X]}
    (hq : q.Monic) {n : ℕ} (hn : (n : K) ≠ 0) (h : p.map (algebraMap R L) = q ^ n) :
    ∃ q₀ : R[X], q₀.Monic ∧ q₀.map (algebraMap R L) = q ∧ q₀ ^ n = p := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hKL : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hmap : (p.map (algebraMap R K)).map (algebraMap K L) = q ^ n := by
    rw [map_map, ← IsScalarTower.algebraMap_eq, h]
  -- First descend `q` to the fraction field.
  obtain ⟨qK, hqK⟩ := (mem_lifts _).1
    (hq.mem_lifts_of_pow_mem_lifts hn.isUnit ((mem_lifts _).2 ⟨_, hmap⟩))
  have hqKm : qK.Monic := monic_map_iff.1 (hqK ▸ hq)
  have hpK : qK ^ n = p.map (algebraMap R K) :=
    map_injective _ hKL (by rw [Polynomial.map_pow, hqK, hmap])
  -- Then use Gauss's lemma: a monic factor of `p` over `K` has coefficients in `R`.
  obtain ⟨q₀, hq₀⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hp (hpK ▸ dvd_pow_self qK hn0)
  rw [hqKm.leadingCoeff, C_1, mul_one] at hq₀
  refine ⟨q₀, monic_of_injective hRK (hq₀ ▸ hqKm), ?_, map_injective _ hRK ?_⟩
  · rw [IsScalarTower.algebraMap_eq R K L, ← map_map, hq₀, hqK]
  · rw [Polynomial.map_pow, hq₀, hpK]

end IntegrallyClosed

end Polynomial
