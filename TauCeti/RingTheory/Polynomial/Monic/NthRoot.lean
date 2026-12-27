/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.Lifts

/-!
# Monic `n`-th roots of polynomials

Let `q` be a monic polynomial over a commutative ring `S` and `n` a natural number. The
coefficients of `q` are determined by those of `q ^ n` whenever `n` can be cancelled, and they can
be computed from them using only ring operations and division by `n`. The basic identity
(`Polynomial.Monic.coeff_pow_sub_pow_mul_natDegree_add_natDegree_sub`) compares two monic
polynomials `p` and `q` of the same degree `g`. Writing
`p ^ n - q ^ n = (∑_{i < n} p ^ i q ^ (n - 1 - i)) (p - q)`, the sum has degree at most `(n - 1) g`
with coefficient `n` there, so `p ^ n - q ^ n` has coefficient `n · c` in degree `(n - 1) g + d`,
where `c` and `d` are the leading coefficient and the degree of `p - q`.
Two consequences, proved in `TauCeti.Algebra.Polynomial.Monic` and
`TauCeti.Algebra.Polynomial.Lifts`, follow.

* **Uniqueness** (`Polynomial.Monic.eq_of_pow_eq_pow`): if `n` is a non-zero-divisor of `S`, two
  monic polynomials with the same `n`-th power are equal.
* **Descent along ring maps** (`Polynomial.Monic.mem_lifts_of_pow_mem_lifts`): if `f : R →+* S` and
  `n` is a unit of `R`, a monic `q` whose `n`-th power has coefficients in the image of `f` has
  itself coefficients in the image of `f`.

Combined with Gauss's lemma for integrally closed domains, this gives integral monic roots
(`Polynomial.Monic.exists_monic_map_eq_of_map_eq_pow`): let `R` be an integrally closed domain with
fraction field `K`, and `L` a nonzero `K`-algebra in which `n` is nonzero. If `p ∈ R[X]` becomes
the `n`-th power of a monic `q ∈ L[X]`, then `q` comes from a monic polynomial over `R` whose
`n`-th power is `p`. For instance, a monic integer polynomial that is the square of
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

* `Polynomial.Monic.exists_monic_map_eq_of_map_eq_pow`: monic `n`-th roots of monic polynomials over
  an integrally closed domain `R` have coefficients in `R`, provided `n` is nonzero in the fraction
  field `K` of `R`.

## References

* J. Caro and H. Pasten, *A Chabauty–Coleman bound for surfaces*, arXiv:2102.01055v2, Lemma 5.2
  and its proof, pp. 16–17.
-/

public section

namespace Polynomial

section IntegrallyClosed

variable {R K L : Type*} [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing L] [Nontrivial L] [Algebra R L] [Algebra K L]
  [IsScalarTower R K L]

/-- **Integral monic `n`-th roots.** Let `R` be an integrally closed ring with fraction field
`K`, `L` a nonzero `K`-algebra, and `n` a natural number which is nonzero in `K`. If a polynomial
`p` over `R` is the `n`-th power of a monic polynomial `q` over `L` (so `p` is automatically
monic), then `q` is the image of a monic polynomial over `R` whose `n`-th power is `p`.

For `R = ℤ` and `K = ℚ`, this says that a monic integer polynomial which is the `n`-th power of a
monic polynomial over a field of characteristic zero, such as `ℚ_ℓ`, is the `n`-th power of a monic
integer polynomial. -/
theorem Monic.exists_monic_map_eq_of_map_eq_pow {p : R[X]} {q : L[X]}
    (hq : q.Monic) {n : ℕ} (hn : (n : K) ≠ 0) (h : p.map (algebraMap R L) = q ^ n) :
    ∃ q₀ : R[X], q₀.Monic ∧ q₀.map (algebraMap R L) = q ∧ q₀ ^ n = p := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hKL : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact hKL.comp hRK
  have hp : p.Monic := monic_of_injective hRL (h ▸ hq.pow n)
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
