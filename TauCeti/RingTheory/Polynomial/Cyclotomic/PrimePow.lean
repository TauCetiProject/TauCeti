/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Distinguished

/-!
# The shifted prime-power cyclotomic polynomials

For a prime `p` and `n : ℕ`, write `ξ_n = Φ_{p ^ n}(X + 1)` for the `p ^ n`-th cyclotomic
polynomial in the variable `T = X` with `1 + T` substituted for `X`, and
`ω_n = (1 + X) ^ p ^ n - 1`. Thus `ξ_0 = X` and, for `n ≥ 0`,

```text
ξ_{n+1} = ∑_{i < p} (1 + X) ^ (i p ^ n),        ω_n = ξ_0 ξ_1 ⋯ ξ_n.
```

In Iwasawa theory, with `1 + T` the image of a topological generator of `Γ ≅ ℤ_p` in the Iwasawa
algebra `O⟦T⟧`, `ω_n` cuts out the group ring of `Γ / Γ ^ p ^ n` and the `ξ_n` are its
cyclotomic factors; they are the polynomials appearing in the growth formula for the quotients
`M / ω_n M` of a finitely generated `O⟦T⟧`-module `M`.

This file develops the ring-theoretic facts about the `ξ_n` that this needs, over an arbitrary
commutative ring `R` unless stated otherwise. Each `ξ_n` is monic of degree `φ(p ^ n)`, with
constant coefficient `p` for `n ≥ 1`. In characteristic `p` it is the monomial `X ^ φ(p ^ n)`.
It is distinguished at every ideal containing `p`, so that Weierstrass division by `ξ_n` is
available in `O⟦T⟧`. When `p` is a prime element of a domain `R` (for instance `R = ℤ_p`) every
`ξ_n` is irreducible: `ξ_0 = X`, and for `n ≥ 1` the polynomial `ξ_n` is Eisenstein at `(p)`.
The file also records the coefficient below the leading one of `Φ_{p ^ (m + 1)}` itself, which is
`1` for `m = 0` and `0` otherwise; it gives the trace of a root of unity of `p`-power order.

Undoing the shift, the congruence `ξ_{n+1} ≡ X ^ φ(p ^ (n + 1))` modulo `p` becomes the integral
decomposition `Φ_{p ^ (n + 1)} = p u + (X - 1) ^ φ(p ^ (n + 1))` with `u(1) = 1`; for `n = 0` it
reads `[p]_q = p u + (q - 1) ^ (p - 1)` for the `q`-integer `[p]_q = 1 + q + ⋯ + q ^ (p - 1)`.
Evaluated at an element `t` of a commutative ring, it shows that the ideals
`(p, Φ_{p ^ (n + 1)}(t))` and `(p, (t - 1) ^ φ(p ^ (n + 1)))` coincide, so that
`(p, Φ_{p ^ (n + 1)}(t))` and `(p, t - 1)` have the same radical, and that
`(t - 1) ^ φ(p ^ (n + 1))` is `p` times a unit at a root `t` of `Φ_{p ^ (n + 1)}` with `t - 1` in
the Jacobson radical. For the `q`-de Rham prism `ℤ_p⟦q - 1⟧` with ideal `([p]_q)`, the equality of
radicals is why completion at `(p, [p]_q)` agrees with completion at `(p, q - 1)`.

## Main results

* `Polynomial.nextCoeff_cyclotomic_prime_pow`: the coefficient below the leading one of
  `Φ_{p ^ (m + 1)}` is `1` for `m = 0` and `0` otherwise.
* `Polynomial.exists_nextCoeff_cyclotomic_add_natDegree_eq_prime_mul`: the coefficient below the
  leading one of `Φ_{p ^ i}` plus its degree is `p * y` with `y * (p - 1) ≤ deg Φ_{p ^ i}`.
* `Polynomial.prod_range_cyclotomic_prime_pow_comp_X_add_one`: `ω_n = ∏_{m ≤ n} ξ_m`.
* `Polynomial.cyclotomic_prime_pow_comp_X_add_one_eq_X_pow`: in characteristic `p`,
  `ξ_n = X ^ φ(p ^ n)`.
* `Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt`: `ξ_n` is distinguished at
  every ideal containing `p`.
* `Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one`: over a domain in which `p` is
  prime, `ξ_n` is irreducible.
* `Polynomial.sq_dvd_eval_cyclotomic_prime_pow_comp_X_add_one_sub`: if `p ∣ t ^ p ^ k` in any
  ring, then `ξ_{n+1}(t) ≡ p` modulo `p ^ 2` for every `n > k`.
* `Polynomial.IsDistinguishedAt.sq_dvd_aeval_cyclotomic_prime_pow_comp_X_add_one_sub`: at a root
  `t` of a polynomial `F` distinguished at `I` with `I ^ e ⊆ (p)` in any `O`-algebra,
  `ξ_{n+1}(t) ≡ p` modulo `p ^ 2` for `n > deg F * e`.
* `Polynomial.exists_cyclotomic_prime_pow_eq_C_mul_add_X_sub_one_pow`:
  `Φ_{p ^ (n + 1)} = p u + (X - 1) ^ φ(p ^ (n + 1))` with `u(1) = 1`, over any ring.
* `Polynomial.exists_natCast_eq_sub_one_pow_mul_add_eval_cyclotomic_prime_pow_mul`: `p` is a
  combination of `(t - 1) ^ φ(p ^ (n + 1))` and `Φ_{p ^ (n + 1)}(t)`.
* `Polynomial.cyclotomic_prime_decomposition`: `[p]_q = p u + (q - 1) ^ (p - 1)` in `ℤ[q]` with
  `u(1) = 1`.
* `Polynomial.span_natCast_eval_cyclotomic_prime_pow_eq_span_natCast_sub_one_pow`,
  `Polynomial.radical_span_natCast_eval_cyclotomic_prime_pow`: `(p, Φ_{p ^ (n + 1)}(t))` equals
  `(p, (t - 1) ^ φ(p ^ (n + 1)))` and has the same radical as `(p, t - 1)`.
* `Polynomial.associated_sub_one_pow_totient_of_isRoot_cyclotomic_prime_pow`: at a root `t` of
  `Φ_{p ^ (n + 1)}` with `t - 1` in the Jacobson radical, `(t - 1) ^ φ(p ^ (n + 1))` is associated
  to `p`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, second edition,
  Grundlehren 323, §5.3, (5.3.5) and (5.3.13)–(5.3.18).
* L. Washington, *Introduction to Cyclotomic Fields*, second edition, GTM 83, §7.1.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §16: the
  `q`-de Rham prism `(ℤ_p⟦q - 1⟧, ([p]_q))`.
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix A: the
  decomposition of `[p]_q` in the denominator estimates for `q`-divided powers.
* S. Meyer and F. Wagner, *q-Hodge complexes and refined TC⁻*, arXiv:2410.23115v4, §3.2,
  proof of Lemma 3.16, for `p` as a combination of a power of `q - 1` and `Φ_{p ^ n}(q)`.
-/

public section

namespace Polynomial

open Finset

/-- `ξ_{n+1} = Φ_{p ^ (n + 1)}(X + 1)` is the geometric sum `∑_{i < p} (1 + X) ^ (i p ^ n)`. -/
theorem cyclotomic_prime_pow_comp_X_add_one_eq_sum {R : Type*} [Ring R] (p : ℕ) [hp : Fact p.Prime]
    (n : ℕ) :
    (cyclotomic (p ^ (n + 1)) R).comp (X + 1) = ∑ i ∈ range p, (1 + X) ^ (i * p ^ n) := by
  have hZ : (cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1) = ∑ i ∈ range p, (1 + X) ^ (i * p ^ n) := by
    simp [cyclotomic_prime_pow_eq_geom_sum hp.out, ← pow_mul, add_comm, mul_comm]
  simpa [Polynomial.map_comp, Polynomial.map_sum, map_cyclotomic_int] using
    congrArg (Polynomial.map (Int.castRingHom R)) hZ

section CommRing

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

/-- The new cyclotomic factor reduces to `p` modulo the full relation at level `n`. -/
theorem X_pow_sub_one_dvd_cyclotomic_prime_pow_sub (n : ℕ) :
    (X ^ p ^ n - 1 : R[X]) ∣ cyclotomic (p ^ (n + 1)) R - p := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp.out]
  have h : (∑ _ ∈ Finset.range p, (1 : R[X])) = p := by simp
  rw [← h, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ ↦ sub_one_dvd_pow_sub_one _ _

/-- `ω_{n+1} = ξ_{n+1} ω_n`, that is,
`Φ_{p ^ (n + 1)}(X + 1) ((1 + X) ^ p ^ n - 1) = (1 + X) ^ p ^ (n + 1) - 1`. -/
theorem cyclotomic_prime_pow_comp_X_add_one_mul (n : ℕ) :
    (cyclotomic (p ^ (n + 1)) R).comp (X + 1) * ((1 + X) ^ p ^ n - 1) =
      (1 + X) ^ p ^ (n + 1) - 1 := by
  have := congr_arg (·.comp (X + 1 : R[X])) (cyclotomic_prime_pow_mul_X_pow_sub_one R p n)
  simpa [mul_comp, add_comm] using this

/-- **`ω_n = ξ_0 ξ_1 ⋯ ξ_n`**: `(1 + X) ^ p ^ n - 1 = ∏_{m ≤ n} Φ_{p ^ m}(X + 1)`. -/
theorem prod_range_cyclotomic_prime_pow_comp_X_add_one (n : ℕ) :
    ∏ m ∈ range (n + 1), (cyclotomic (p ^ m) R).comp (X + 1) = (1 + X) ^ p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, mul_comm, cyclotomic_prime_pow_comp_X_add_one_mul]

/-- The constant coefficient of `ξ_{n+1}` is `p`. -/
@[simp]
theorem coeff_zero_cyclotomic_prime_pow_comp_X_add_one (n : ℕ) :
    ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).coeff 0 = p := by
  simp [coeff_zero_eq_eval_zero, eval_comp]

/-- In characteristic `p`, `ξ_n = Φ_{p ^ n}(X + 1)` is the monomial `X ^ φ(p ^ n)`. -/
theorem cyclotomic_prime_pow_comp_X_add_one_eq_X_pow [CharP R p] (n : ℕ) :
    (cyclotomic (p ^ n) R).comp (X + 1) = X ^ (p ^ n).totient := by
  rcases n with _ | n
  · simp
  have h := cyclotomic_mul_prime_pow_eq R (p := p) (m := 1) hp.out.not_dvd_one n.succ_pos
  rw [mul_one] at h
  simp [h, Nat.totient_prime_pow_succ hp.out, Nat.mul_sub_one, ← pow_succ]

/-- **`ξ_n` is distinguished at every ideal containing `p`**: it is monic and its non-leading
coefficients lie in `I`. For `n = 0` this is the statement for `ξ_0 = X`. For `n ≥ 1`, over `ℤ`
it is the Eisenstein property of `Φ_{p ^ n}(X + 1)` at `p`, and the general case is its image. -/
theorem cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt {I : Ideal R} (hI : (p : R) ∈ I)
    (n : ℕ) : ((cyclotomic (p ^ n) R).comp (X + 1)).IsDistinguishedAt I := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, monic_cyclotomic_comp_X_add_one _⟩
  rcases n with _ | n
  · have hX : (cyclotomic (p ^ 0) R).comp (X + 1) = X := by simp
    rw [hX] at hk ⊢
    rcases subsingleton_or_nontrivial R with hR | hR
    · simp [Subsingleton.elim ((X : R[X]).coeff k) 0]
    · rw [natDegree_X, Nat.lt_one_iff] at hk
      simp [hk]
  · have hZ := (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n).isWeaklyEisensteinAt.map
      (Int.castRingHom R)
    have hmap : ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map (Int.castRingHom R) =
        (cyclotomic (p ^ (n + 1)) R).comp (X + 1) := by
      simp [map_comp]
    rw [hmap] at hZ
    refine Ideal.map_le_iff_le_comap.2 ?_ (hZ.mem hk)
    rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using hI

/-- Over a domain in which `p` is a prime element, `ξ_{n+1} = Φ_{p ^ (n + 1)}(X + 1)` is Eisenstein
at `(p)`. This generalises Mathlib's `cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt` from `ℤ`
to, for instance, `ℤ_p`. -/
theorem cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_of_prime [IsDomain R]
    (hpR : Prime (p : R)) (n : ℕ) :
    ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).IsEisensteinAt (Ideal.span {(p : R)}) := by
  have hD := cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
    (Ideal.mem_span_singleton_self (p : R)) (n + 1)
  refine ⟨?_, hD.mem, ?_⟩
  · rw [hD.monic.leadingCoeff, Ideal.mem_span_singleton]
    exact hpR.not_dvd_one
  · rw [coeff_zero_cyclotomic_prime_pow_comp_X_add_one, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_two]
    intro h
    exact hpR.not_dvd_one ((mul_dvd_mul_iff_left hpR.ne_zero).1 (by simpa using h))

/-- **`ξ_n = Φ_{p ^ n}(X + 1)` is irreducible** over a domain in which `p` is a prime element, such
as `ℤ_p`: `ξ_0 = X`, and for `n ≥ 1` it is Eisenstein at `(p)`. -/
theorem irreducible_cyclotomic_prime_pow_comp_X_add_one [IsDomain R] (hpR : Prime (p : R))
    (n : ℕ) : Irreducible ((cyclotomic (p ^ n) R).comp (X + 1)) := by
  rcases n with _ | n
  · simpa using irreducible_X
  · exact (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_of_prime p hpR n).irreducible
      ((Ideal.span_singleton_prime hpR.ne_zero).2 hpR)
      (monic_cyclotomic_comp_X_add_one _).isPrimitive
      (by simpa using Nat.totient_pos.2 (pow_pos hp.out.pos _))

/-- The coefficient below the leading one of the cyclotomic polynomial of order `p ^ (m + 1)`
is `1` for `m = 0` and `0` otherwise. -/
theorem nextCoeff_cyclotomic_prime_pow (m : ℕ) :
    (cyclotomic (p ^ (m + 1)) R).nextCoeff = if m = 0 then 1 else 0 := by
  -- Over the zero ring both sides are `0`.
  nontriviality R
  have hp2 := hp.out.two_le
  have hpos : 0 < p ^ m := pow_pos hp.out.pos m
  have hdeg : (cyclotomic (p ^ (m + 1)) R).natDegree = p ^ m * (p - 1) := by
    rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out]
  have hdeg0 : p ^ m * (p - 1) ≠ 0 := Nat.mul_ne_zero hpos.ne' (by omega)
  rw [nextCoeff, hdeg, ite_eq_right hdeg0, cyclotomic_prime_pow_eq_geom_sum hp.out, finsetSum_coeff]
  simp_rw [← pow_mul, coeff_X_pow]
  split_ifs with hm
  · subst hm
    simp only [pow_zero, one_mul]
    rw [sum_eq_single (p - 2) (fun b _ hb ↦ ite_eq_right fun h ↦ absurd (by omega) hb)
      (fun h ↦ absurd (mem_range.mpr (by omega)) h), ite_eq_left (by omega)]
  · refine sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ ?_
    -- `p ^ m` divides `p ^ m * i` and `p ^ m * (p - 1)`, hence `1`, but `p ^ m ≥ p ≥ 2`.
    have hpm : 2 ≤ p ^ m := le_trans hp2 (Nat.le_self_pow hm p)
    have h' : p ^ m * (p - 1) = p ^ m * i + 1 := by omega
    have h1 : p ^ m ∣ 1 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp (h' ▸ dvd_mul_right _ _)
    exact absurd (Nat.dvd_one.mp h1) (by omega)

end CommRing

/-- For a prime `p`, the coefficient below the leading one of `Φ_{p ^ i}` plus its degree is
`p * y` for some natural number `y` with `y * (p - 1) ≤ deg Φ_{p ^ i}`. -/
theorem exists_nextCoeff_cyclotomic_add_natDegree_eq_prime_mul (R : Type*) [Ring R] {p : ℕ}
    (hp : p.Prime) (i : ℕ) :
    ∃ y : ℕ, y * (p - 1) ≤ (cyclotomic (p ^ i) R).natDegree ∧
      (cyclotomic (p ^ i) R).nextCoeff + (cyclotomic (p ^ i) R).natDegree = p * y := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, by simp, Subsingleton.elim _ _⟩
  have hnext (m : ℕ) :
      (cyclotomic (p ^ (m + 1)) R).nextCoeff = if m = 0 then 1 else 0 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← map_cyclotomic_int, nextCoeff_map_eq_of_isUnit_leadingCoeff _
      (by simp [(cyclotomic.monic _ ℤ).leadingCoeff]), nextCoeff_cyclotomic_prime_pow,
      apply_ite (Int.castRingHom R), map_one, map_zero]
  have hp1 : ((p - 1 : ℕ) : R) = p - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rcases i with _ | _ | j
  · refine ⟨0, by simp, ?_⟩
    rw [pow_zero, cyclotomic_one, ← C_1, nextCoeff_X_sub_C, natDegree_X_sub_C]
    simp
  · refine ⟨1, by simp [natDegree_cyclotomic, Nat.totient_prime hp], ?_⟩
    rw [hnext, natDegree_cyclotomic, zero_add, pow_one,
      Nat.totient_prime hp, hp1]
    simp
  · have hdeg : (cyclotomic (p ^ (j + 1 + 1)) R).natDegree = p * (p ^ j * (p - 1)) := by
      rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp]
      ring
    refine ⟨p ^ j * (p - 1), ?_, ?_⟩
    · rw [hdeg, mul_comm p]
      exact Nat.mul_le_mul_left _ (Nat.sub_le p 1)
    · rw [hnext, hdeg]
      simp

open scoped IsMulCommutative in
/-- **`ξ_{n+1}(t) ≡ p` modulo `p ^ 2` once `t ^ p ^ k` is divisible by `p` and `n > k`.**

Holds over any ring `R`, not necessarily commutative. On a commutative ring in which `p` lies in
the Jacobson radical, this says that `ξ_{n+1}(t)` is `p` times a unit; this is how the cyclotomic
factors act on a finite free quotient `O⟦T⟧ ⧸ (F)` of the Iwasawa algebra by a distinguished
polynomial `F` (NSW Lemma 5.3.18). -/
theorem sq_dvd_eval_cyclotomic_prime_pow_comp_X_add_one_sub {R : Type*} [Ring R] (p : ℕ)
    [hp : Fact p.Prime] {t : R} {k n : ℕ} (ht : (p : R) ∣ t ^ p ^ k) (hkn : k < n) :
    (p : R) ^ 2 ∣ ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).eval t - p := by
  have hk : (p : R) ∣ (1 + t) ^ p ^ k - 1 := by
    simpa using
      (hp.out.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.one_right (1 + t)) k).1 (by simpa using ht)
  have hn : (p : R) ^ 2 ∣ (1 + t) ^ p ^ n - 1 := by
    obtain ⟨c, hc⟩ := hk
    let c' : Algebra.adjoin ℤ {c} := ⟨c, Algebra.self_mem_adjoin_singleton ℤ c⟩
    have hk1 : (p : R) ^ 2 ∣ (1 + t) ^ p ^ (k + 1) - 1 := by
      have hdvd := dvd_sub_pow_of_dvd_sub (p := p) (a := 1 + (p : Algebra.adjoin ℤ {c}) * c')
        (b := 1) (by simp) 1
      simpa [c', pow_succ p k, pow_mul, eq_add_of_sub_eq' hc] using
        _root_.map_dvd (Algebra.adjoin ℤ {c}).val hdvd
    exact hk1.trans (dvd_pow_sub_one_of_dvd (Nat.pow_dvd_pow p hkn))
  have heval_pow (m : ℕ) : ((1 + X : R[X]) ^ m).eval t = (1 + t) ^ m := by
    simpa [aeval_def, eval₂_eq_eval_map] using map_pow (aeval (R := ℤ) t) (1 + X) m
  have hsum : ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).eval t - p =
      ∑ i ∈ range p, (((1 + t) ^ p ^ n) ^ i - 1) := by
    rw [cyclotomic_prime_pow_comp_X_add_one_eq_sum, eval_finsetSum]
    simp [heval_pow, sum_sub_distrib, ← pow_mul, mul_comm]
  rw [hsum]
  exact dvd_sum fun i _ ↦ hn.trans (sub_one_dvd_pow_sub_one _ i)

/-! ### The decomposition `Φ_{p ^ (n + 1)} = p u + (X - 1) ^ φ(p ^ (n + 1))` -/

/-- **`Φ_{p ^ (n + 1)}` is `p` times a polynomial with value `1` at `1`, plus
`(X - 1) ^ φ(p ^ (n + 1))`.** The decomposition and the normalization `u(1) = 1` hold over every
ring `R`, including those in which `p` is a zero divisor, where `u(1) = 1` does not follow from
evaluating the decomposition at `1`. Its case `R = ℤ`, `n = 0` is
`Polynomial.cyclotomic_prime_decomposition`. -/
theorem exists_cyclotomic_prime_pow_eq_C_mul_add_X_sub_one_pow {R : Type*} [Ring R] (p : ℕ)
    [hp : Fact p.Prime] (n : ℕ) :
    ∃ u : R[X], cyclotomic (p ^ (n + 1)) R = C (p : R) * u + (X - 1) ^ (p ^ (n + 1)).totient ∧
      u.eval 1 = 1 := by
  -- Over `ℤ`, Habiro's congruence for the orders `p ^ (n + 1)` and `1` gives `v` with
  -- `Φ_{p ^ (n + 1)} - (X - 1) ^ φ(p ^ (n + 1)) = p v`.
  obtain ⟨v, hv⟩ := TauCeti.C_dvd_cyclotomic_prime_pow_mul_sub_pow ℤ hp.out.not_dvd_one (n + 1)
  rw [mul_one, cyclotomic_one] at hv
  -- Evaluating at `1`, where `Φ_{p ^ (n + 1)}(1) = p`, gives `p = p * v(1)`.
  have hv1 : v.eval 1 = 1 := by
    have h := congrArg (eval 1) hv
    simp only [eval_sub, eval_pow, eval_X, eval_one, sub_self,
      zero_pow (Nat.totient_pos.2 (pow_pos hp.out.pos _)).ne', sub_zero, eval_mul, eval_C,
      eval_one_cyclotomic_prime_pow] at h
    exact (mul_right_eq_self₀.1 h.symm).resolve_right (by exact_mod_cast hp.out.ne_zero)
  -- Over `R`, take `u` to be the image of `v`, which keeps `u(1) = 1` even when `p` is a zero
  -- divisor in `R`.
  refine ⟨v.map (Int.castRingHom R), ?_, by simp [eval_one_map, hv1]⟩
  simpa [map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    sub_eq_iff_eq_add] using congrArg (Polynomial.map (Int.castRingHom R)) hv

/-- **The integral decomposition `[p]_q = p u + (q - 1) ^ (p - 1)` with `u(1) = 1`**, for the
`p`-th cyclotomic polynomial `[p]_q = 1 + q + ⋯ + q ^ (p - 1)` over `ℤ`. For instance `u = 1` at
`p = 2`, since `[2]_q = 2 + (q - 1)`, and `u = q` at `p = 3`, since `[3]_q = 3 q + (q - 1) ^ 2`.
In the `q`-de Rham prism `ℤ_p⟦q - 1⟧` with ideal `([p]_q)`, it makes `(q - 1) ^ (p - 1)` and `p`
differ by a unit modulo `[p]_q`
(`Polynomial.associated_sub_one_pow_totient_of_isRoot_cyclotomic_prime_pow`), and it identifies
the radicals of `(p, [p]_q)` and `(p, q - 1)`
(`Polynomial.radical_span_natCast_eval_cyclotomic_prime_pow`). -/
theorem cyclotomic_prime_decomposition (p : ℕ) [Fact p.Prime] :
    ∃ u : ℤ[X], cyclotomic p ℤ = C (p : ℤ) * u + (X - 1) ^ (p - 1) ∧ u.eval 1 = 1 := by
  simpa [Nat.totient_prime (Fact.out : p.Prime)] using
    exists_cyclotomic_prime_pow_eq_C_mul_add_X_sub_one_pow (R := ℤ) p 0

section Eval

variable {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime]

/-- **The decomposition evaluated at an element**: for every `t` in a commutative ring,
`Φ_{p ^ (n + 1)}(t) = p (1 + (t - 1) w) + (t - 1) ^ φ(p ^ (n + 1))` for some `w`. -/
theorem exists_eval_cyclotomic_prime_pow_eq_natCast_mul_add_sub_one_pow (t : S) (n : ℕ) :
    ∃ w : S, (cyclotomic (p ^ (n + 1)) S).eval t =
      p * (1 + (t - 1) * w) + (t - 1) ^ (p ^ (n + 1)).totient := by
  obtain ⟨u, hu, hu1⟩ := exists_cyclotomic_prime_pow_eq_C_mul_add_X_sub_one_pow (R := S) p n
  obtain ⟨v, hv⟩ : X - C 1 ∣ u - 1 := dvd_iff_isRoot.2 (by simp [IsRoot, hu1])
  refine ⟨v.eval t, ?_⟩
  rw [hu, eq_add_of_sub_eq' hv]
  simp

/-- For every `t` in a commutative ring, `p = (t - 1) ^ φ(p ^ (n + 1)) a + Φ_{p ^ (n + 1)}(t) b` for
some `a` and `b`. For `p = 2`, `n = 0` one can take `a = -1` and `b = 1`. -/
theorem exists_natCast_eq_sub_one_pow_mul_add_eval_cyclotomic_prime_pow_mul (t : S) (n : ℕ) :
    ∃ a b : S, (p : S) = (t - 1) ^ (p ^ (n + 1)).totient * a +
      (cyclotomic (p ^ (n + 1)) S).eval t * b := by
  obtain ⟨w, hw⟩ := exists_eval_cyclotomic_prime_pow_eq_natCast_mul_add_sub_one_pow p t n
  -- `1 + (t - 1) w` is a unit modulo every power of `t - 1`.
  have hv := mul_neg_geom_sum (-((t - 1) * w)) (p ^ (n + 1)).totient
  rw [neg_pow, mul_pow] at hv
  refine ⟨p * (-1) ^ (p ^ (n + 1)).totient * w ^ (p ^ (n + 1)).totient -
    ∑ i ∈ range (p ^ (n + 1)).totient, (-((t - 1) * w)) ^ i,
    ∑ i ∈ range (p ^ (n + 1)).totient, (-((t - 1) * w)) ^ i, ?_⟩
  rw [hw]
  linear_combination -(p : S) * hv

/-- The ideals `(p, Φ_{p ^ (n + 1)}(t))` and `(p, (t - 1) ^ φ(p ^ (n + 1)))` coincide. For
`t = q` and `n = 0` these are `(p, [p]_q)` and `(p, (q - 1) ^ (p - 1))`. -/
theorem span_natCast_eval_cyclotomic_prime_pow_eq_span_natCast_sub_one_pow (t : S) (n : ℕ) :
    Ideal.span {(p : S), (cyclotomic (p ^ (n + 1)) S).eval t} =
      Ideal.span {(p : S), (t - 1) ^ (p ^ (n + 1)).totient} := by
  obtain ⟨w, hw⟩ := exists_eval_cyclotomic_prime_pow_eq_natCast_mul_add_sub_one_pow p t n
  rw [hw, add_comm, Ideal.span_pair_add_left_mul]

/-- The ideal `(p, Φ_{p ^ (n + 1)}(t))` is contained in `(p, t - 1)`. -/
theorem span_natCast_eval_cyclotomic_prime_pow_le_span_natCast_sub_one (t : S) (n : ℕ) :
    Ideal.span {(p : S), (cyclotomic (p ^ (n + 1)) S).eval t} ≤ Ideal.span {(p : S), t - 1} := by
  rw [span_natCast_eval_cyclotomic_prime_pow_eq_span_natCast_sub_one_pow, Ideal.span_le,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.subset_span (by simp), Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) _
    (Nat.totient_pos.2 (pow_pos hp.out.pos _))⟩

/-- **The ideals `(p, Φ_{p ^ (n + 1)}(t))` and `(p, t - 1)` have the same radical.** For `t = q`
and `n = 0` this identifies the radicals of `(p, [p]_q)` and `(p, q - 1)`. As both ideals are
finitely generated, each then contains a power of the other, so they define the same adic
topology. -/
theorem radical_span_natCast_eval_cyclotomic_prime_pow (t : S) (n : ℕ) :
    (Ideal.span {(p : S), (cyclotomic (p ^ (n + 1)) S).eval t}).radical =
      (Ideal.span {(p : S), t - 1}).radical := by
  refine le_antisymm
    (Ideal.radical_mono (span_natCast_eval_cyclotomic_prime_pow_le_span_natCast_sub_one p t n))
    (Ideal.radical_le_radical_iff.2 ?_)
  rw [span_natCast_eval_cyclotomic_prime_pow_eq_span_natCast_sub_one_pow, Ideal.span_le,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.le_radical (Ideal.subset_span (by simp)),
    ⟨(p ^ (n + 1)).totient, Ideal.subset_span (by simp)⟩⟩

/-- **At a root `t` of `Φ_{p ^ (n + 1)}` with `t - 1` in the Jacobson radical,
`(t - 1) ^ φ(p ^ (n + 1))` is `p` times a unit.** This applies to the image of `q` in the quotient
`A⟦q - 1⟧ ⧸ ([p]_q)` for any commutative ring `A`, such as the quotient `ℤ_p⟦q - 1⟧ ⧸ ([p]_q)` of
the `q`-de Rham prism, where `(q - 1) ^ (p - 1)` and `p` thus differ by a unit. For a primitive
root of unity in a domain the Jacobson hypothesis is not needed
(`IsPrimitiveRoot.associated_sub_one_pow_totient_prime_pow`). -/
theorem associated_sub_one_pow_totient_of_isRoot_cyclotomic_prime_pow {t : S} {n : ℕ}
    (ht : (cyclotomic (p ^ (n + 1)) S).IsRoot t) (hj : t - 1 ∈ Ring.jacobson S) :
    Associated ((t - 1) ^ (p ^ (n + 1)).totient) (p : S) := by
  obtain ⟨w, hw⟩ := exists_eval_cyclotomic_prime_pow_eq_natCast_mul_add_sub_one_pow p t n
  have hunit : IsUnit (-(1 + (t - 1) * w)) := by
    simpa [add_comm] using (Ring.mem_jacobson_iff.1 hj w).neg
  refine Associated.symm ⟨hunit.unit, ?_⟩
  rw [IsUnit.unit_spec]
  linear_combination hw - ht.eq_zero

end Eval

end Polynomial

namespace Polynomial.IsDistinguishedAt

variable {O : Type*} [CommRing O] {I : Ideal O} {F : O[X]} {p e : ℕ} [hp : Fact p.Prime]

/-- If `F` is distinguished at `I` and `I ^ e ⊆ (p)`, then at every root `t` of `F` in an
`O`-algebra `S`, not necessarily commutative, `ξ_{n+1}(t) = Φ_{p ^ (n + 1)}(1 + t)` is congruent
to `p` modulo `p ^ 2` for every `n > deg F * e`. -/
theorem sq_dvd_aeval_cyclotomic_prime_pow_comp_X_add_one_sub (hF : F.IsDistinguishedAt I)
    (hI : I ^ e ≤ Ideal.span {(p : O)}) {S : Type*} [Ring S] [Algebra O S] {t : S}
    (ht : aeval t F = 0) {n : ℕ} (hn : F.natDegree * e < n) :
    (p : S) ^ 2 ∣ aeval t ((cyclotomic (p ^ (n + 1)) O).comp (X + 1)) - p := by
  have hdvd : (p : S) ∣ t ^ p ^ (F.natDegree * e) :=
    (map_natCast (algebraMap O S) p ▸ hF.algebraMap_dvd_pow_of_aeval_eq_zero hI ht).trans
      (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le)
  rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_comp, map_cyclotomic, Polynomial.map_add,
    map_X, Polynomial.map_one]
  exact sq_dvd_eval_cyclotomic_prime_pow_comp_X_add_one_sub p hdvd hn

end Polynomial.IsDistinguishedAt
