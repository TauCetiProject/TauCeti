/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency

import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Resultants of cyclotomic polynomials

Over `ℤ`, the absolute value of the resultant of two cyclotomic polynomials `Φ_m` and `Φ_n` is the
adjacency index of `m` and `n` (`TauCeti.cycloAdjIndex`) raised to the totient of `gcd(m, n)`:

`|Res(Φ_m, Φ_n)| = cycloAdjIndex m n ^ φ(gcd(m, n))`.

So for `n ≥ 1` and `m = n * p ^ a`, with `p` prime and `a > 0`, it is `p ^ φ(n)`. For distinct
orders neither of which is the other times a positive power of a prime it is `1`, while equal
positive orders have resultant `0`.

For a monic `g`, the resultant of `g` and `p` is the norm of the class of `p` in `ℤ[X] / (g)`
(`AdjoinRoot.norm_mk_eq_resultant`), so up to sign it depends only on the ideal `(g, p)`
(`Polynomial.Monic.resultant_dvd_resultant_of_mem_span`). For a prime `p` and `e ≠ 0` the ideal
`(Φ_n, Φ_{n p ^ e})` is `(p, Φ_n)` (`TauCeti.span_cyclotomic_mul_prime_pow_eq`), and the resultant
of `Φ_n` and the constant `p` is `p ^ φ(n)`. Distinct orders neither of which is the other times a
positive power of a prime have coprime cyclotomic polynomials
(`TauCeti.isCoprime_cyclotomic_of_cycloAdjIndex_eq_one`), so their resultant is a unit.

The resultant is not the smallest positive integer in the ideal `(Φ_m, Φ_n)`: for the orders `12`
and `3` the resultant is `± 4 = ± 2 ^ φ(3)`, while the ideal contains `2`.

## Main results

* `TauCeti.natAbs_resultant_cyclotomic_mul_prime_pow`: `|Res(Φ_n, Φ_{n p ^ e})| = p ^ φ(n)` for a
  prime `p` and `e ≠ 0`.
* `TauCeti.natAbs_resultant_cyclotomic`: `|Res(Φ_m, Φ_n)| = cycloAdjIndex m n ^ φ(gcd(m, n))`.
* `Polynomial.resultant_cyclotomic_one_left`: `Res(Φ_1, g) = g(1)` over any commutative ring.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), Lemma 4.1, p. 1134.
* S. Louboutin, *Resultants of cyclotomic polynomials*, Publ. Math. Debrecen **50** (1997),
  75–77, the theorem on p. 75: the resultant for distinct orders `m > n > 1`. The proof here goes
  through the ideal `(Φ_m, Φ_n)` instead.
-/

public section

open Polynomial

namespace TauCeti

/-- For a prime `p` and `e ≠ 0`, the resultant of `Φ_n` and `Φ_{n p ^ e}` over `ℤ` is
`± p ^ φ(n)`. -/
theorem natAbs_resultant_cyclotomic_mul_prime_pow (n : ℕ) {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    ((cyclotomic n ℤ).resultant (cyclotomic (n * p ^ e) ℤ)).natAbs = p ^ n.totient := by
  -- The two polynomials generate the ideal `(p, Φ_n)`, so up to sign their resultant is that of
  -- `Φ_n` and the constant `p`, which is `p ^ φ(n)`.
  have hspan := span_cyclotomic_mul_prime_pow_eq (R := ℤ) n hp he
  have hm := cyclotomic.monic n ℤ
  have h₁ : (cyclotomic n ℤ).resultant (cyclotomic (n * p ^ e) ℤ) ∣
      (cyclotomic n ℤ).resultant (C (p : ℤ)) :=
    hm.resultant_dvd_resultant_of_mem_span (by rw [hspan]; exact Ideal.subset_span (by simp))
  have h₂ : (cyclotomic n ℤ).resultant (C (p : ℤ)) ∣
      (cyclotomic n ℤ).resultant (cyclotomic (n * p ^ e) ℤ) :=
    hm.resultant_dvd_resultant_of_mem_span
      (by rw [Set.pair_comm]; exact cyclotomic_mul_prime_pow_mem_span n hp e)
  rw [Int.natAbs_eq_of_dvd_dvd h₁ h₂, natDegree_C, resultant_C_zero_right, natDegree_cyclotomic]
  simp

/-- **Resultants of cyclotomic polynomials.** Over `ℤ`, `|Res(Φ_m, Φ_n)|` is the adjacency index of
`m` and `n` raised to the totient of `gcd(m, n)`. For `n ≥ 1` and `m = n * p ^ a`, with `p` prime
and `a > 0`, it is `p ^ φ(n)`. For distinct orders neither of which is the other times a positive
power of a prime it is `1`. Equal positive orders give `0`. -/
theorem natAbs_resultant_cyclotomic (m n : ℕ) :
    ((cyclotomic m ℤ).resultant (cyclotomic n ℤ)).natAbs =
      cycloAdjIndex m n ^ (m.gcd n).totient := by
  rcases eq_or_ne m n with rfl | hmn
  · rw [cycloAdjIndex_self, Nat.gcd_self]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hφ := (Nat.totient_pos.2 (Nat.pos_of_ne_zero hm)).ne'
    rw [resultant_self_eq_zero _ (by rwa [natDegree_cyclotomic]), zero_pow hφ, Int.natAbs_zero]
  by_cases h1 : cycloAdjIndex m n = 1
  · rw [h1, one_pow, ← Int.isUnit_iff_natAbs_eq,
      isUnit_resultant_iff_isCoprime (cyclotomic.monic m ℤ)]
    exact isCoprime_cyclotomic_of_cycloAdjIndex_eq_one h1
  -- Otherwise one order is the other times a positive power of a prime `p`, which is the index.
  obtain rfl | ⟨p, a, hp, ha, rfl | rfl⟩ := cycloAdjIndex_ne_one_iff.1 h1
  · exact absurd rfl hmn
  · have hn : n ≠ 0 := by rintro rfl; simp at hmn
    rw [cycloAdjIndex_mul_prime_pow_self hn hp ha.ne', Nat.gcd_eq_right (dvd_mul_right n _),
      resultant_comm]
    simpa [Int.natAbs_mul] using natAbs_resultant_cyclotomic_mul_prime_pow n hp ha.ne'
  · have hm : m ≠ 0 := by rintro rfl; simp at hmn
    rw [cycloAdjIndex_self_mul_prime_pow hm hp ha.ne', Nat.gcd_eq_left (dvd_mul_right m _)]
    exact natAbs_resultant_cyclotomic_mul_prime_pow m hp ha.ne'

end TauCeti

namespace Polynomial

/-- The resultant of `Φ₁ = X - 1` and `g` is the value `g(1)`. -/
theorem resultant_cyclotomic_one_left {R : Type*} [CommRing R] (g : R[X]) :
    resultant (cyclotomic 1 R) g = g.eval 1 := by
  have h := resultant_X_sub_C_left g g.natDegree 1 le_rfl
  rw [map_one, ← cyclotomic_one] at h
  nontriviality R
  rwa [natDegree_cyclotomic, Nat.totient_one]

end Polynomial
