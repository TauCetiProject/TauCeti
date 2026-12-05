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

import Mathlib.NumberTheory.Basic
import TauCeti.Algebra.Ring.SubOnePow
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

## Main results

* `Polynomial.aeval_sub_one_cyclotomic_prime_pow_comp_X_add_one_eq_zero_iff`: a primitive
  `p ^ r`-th root `ζ` makes `ξ_k(ζ - 1)` vanish exactly when `k = r`.
* `Polynomial.nextCoeff_cyclotomic_prime_pow`: the coefficient below the leading one of
  `Φ_{p ^ (m + 1)}` is `1` for `m = 0` and `0` otherwise.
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

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, second edition,
  Grundlehren 323, §5.3, (5.3.5) and (5.3.13)–(5.3.18).
* L. Washington, *Introduction to Cyclotomic Fields*, second edition, GTM 83, §7.1.
-/

public section

namespace Polynomial

open Finset

section Roots

variable {p : ℕ} {O L : Type*} [CommRing O] [CommRing L] [IsDomain L] [Algebra O L]
  [NeZero (p : L)] {ζ : L} {r : ℕ}

/-- If `ζ` is a primitive `p ^ r`-th root of unity in a domain where `p ≠ 0`, then `ζ - 1` is a
root of `Φ_{p ^ k}(1 + X)` exactly when `k = r`. -/
theorem aeval_sub_one_cyclotomic_prime_pow_comp_X_add_one_eq_zero_iff (hp : p ≠ 1)
    (hζ : IsPrimitiveRoot ζ (p ^ r)) (k : ℕ) :
    aeval (ζ - 1) ((cyclotomic (p ^ k) O).comp (X + 1)) = 0 ↔ k = r := by
  have : NeZero ((p ^ k : ℕ) : L) := ⟨by simpa using pow_ne_zero k (NeZero.ne (p : L))⟩
  rw [aeval_comp, map_add, aeval_X, map_one, sub_add_cancel, aeval_def, eval₂_eq_eval_map,
    map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
  refine ⟨fun h ↦ Nat.pow_right_injective ?_ (h.unique hζ), fun h ↦ h ▸ hζ⟩
  have := NeZero.ne (p : L)
  have : p ≠ 0 := by rintro rfl; simp_all
  omega

end Roots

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
