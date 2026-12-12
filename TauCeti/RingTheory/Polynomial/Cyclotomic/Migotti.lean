/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.NumberTheory.FrobeniusNumber

/-!
# Migotti's theorem on the coefficients of `Φ_{pq}`

For primes `p` and `q`, every coefficient of the cyclotomic polynomial `Φ_{pq}` lies in
`{-1, 0, 1}`. For `p = q` this follows from `Φ_{p²}(X) = Φ_p(X^p)`.

For `p ≠ q`, write `(p - 1) * (q - 1) = r * p + s * q` with natural numbers `r` and `s`. Then
`Φ_{pq} = A - X^{-pq} B`, where `A` is the sum of the monomials `X^{p i + q j}` for `i ≤ r` and
`j ≤ s`, and `B` is the sum of the monomials `X^{p i + q j}` for `r < i < q` and `s < j < p`. Both
identities follow from the product formula `Φ_{pq} (X^p - 1) (X^q - 1) = (X^{pq} - 1) (X - 1)`.
For `j < p`, the exponents `p i + q j` are pairwise distinct, so `A` and `B` have coefficients in
`{0, 1}`.

## Main statements

* `Polynomial.coeff_sum_X_pow`: the coefficient of `X^n` in a sum of pairwise distinct monomials
  `X^e`, `e ∈ u`, is `1` if `n ∈ u` and `0` otherwise.
* `Polynomial.cyclotomic_mul_mul_X_pow_sub_one`: the product formula
  `Φ_{pq} (X^p - 1) (X^q - 1) = (X^{pq} - 1) (X - 1)` over every ring.
* `Polynomial.X_pow_mul_cyclotomic_mul_eq_sub`: the decomposition
  `X^{pq} Φ_{pq} = X^{pq} A - B` over every ring.
* `Polynomial.coeff_cyclotomic_mul_mem`: **Migotti's theorem**, for primes `p` and `q` every
  coefficient of `Φ_{pq}` in `ℤ[X]` lies in `{-1, 0, 1}`.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, Exercise 21.10, p. 264.
* lean-POLY (https://github.com/bjbraams/lean-POLY, Apache-2.0),
  `POLY/Cyclotomic/Coefficients.lean`: a prior formalization of the product formula and of
  Migotti's theorem.
-/

public section

open Finset

namespace Polynomial

/-- The coefficient of `X ^ n` in `∑ e ∈ u, X ^ e` is `1` if `n ∈ u` and `0` otherwise. -/
theorem coeff_sum_X_pow {R : Type*} [Semiring R] (u : Finset ℕ) (n : ℕ) :
    (∑ e ∈ u, (X : R[X]) ^ e).coeff n = if n ∈ u then 1 else 0 := by
  simp only [finsetSum_coeff, coeff_X_pow, sum_ite_eq]

/-- **The product formula for `Φ_{pq}`**: for distinct primes `p` and `q`,
`Φ_{pq} (X^p - 1) (X^q - 1) = (X^{pq} - 1) (X - 1)` over every ring. -/
theorem cyclotomic_mul_mul_X_pow_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (R : Type*) [Ring R] :
    cyclotomic (p * q) R * ((X ^ p - 1) * (X ^ q - 1)) = (X ^ (p * q) - 1) * (X - 1) := by
  -- the identity in `ℤ[X]` maps to every ring
  suffices h : cyclotomic (p * q) ℤ * ((X ^ p - 1) * (X ^ q - 1)) =
      (X ^ (p * q) - 1) * (X - 1) by
    simpa only [map_mul, map_sub, map_one, map_pow, coe_mapRingHom, map_X, map_cyclotomic] using
      congrArg (mapRingHom (Int.castRingHom R)) h
  have : Fact p.Prime := ⟨hp⟩
  have hqp : ¬ q ∣ p := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have h1 := cyclotomic_expand_eq_cyclotomic_mul hq hqp ℤ
  have h2 := congrArg (expand ℤ q) (cyclotomic_prime_mul_X_sub_one ℤ p)
  simp only [map_mul, map_sub, map_one, map_pow, expand_X, h1] at h2
  have h3 := cyclotomic_prime_mul_X_sub_one ℤ p
  rw [← pow_mul, mul_comm q p] at h2
  linear_combination (X - 1) * h2 - (cyclotomic (p * q) ℤ * (X ^ q - 1)) * h3

/-- **The decomposition of `Φ_{pq}`**: for primes `p` and `q` with
`(p - 1) * (q - 1) = r * p + s * q` (this forces `p ≠ q`), `X^{pq} Φ_{pq} = X^{pq} A - B` over
every ring, where `A` is the sum of `X^{p i + q j}` for `i ≤ r`, `j ≤ s`, and `B` is the sum of
`X^{p i + q j}` for `r < i < q`, `s < j < p`. Each exponent of `B` is at least `p * q + 1`, so
this is the identity `Φ_{pq} = A - X^{-pq} B` multiplied by `X^{pq}`. -/
theorem X_pow_mul_cyclotomic_mul_eq_sub {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hrs : (p - 1) * (q - 1) = r * p + s * q) (R : Type*) [Ring R] :
    X ^ (p * q) * cyclotomic (p * q) R =
      X ^ (p * q) * ∑ x ∈ range (r + 1) ×ˢ range (s + 1), X ^ (p * x.1 + q * x.2) -
        ∑ x ∈ Ico (r + 1) q ×ˢ Ico (s + 1) p, X ^ (p * x.1 + q * x.2) := by
  -- the identity in `ℤ[X]` maps to every ring
  suffices h : X ^ (p * q) * cyclotomic (p * q) ℤ =
      X ^ (p * q) * ∑ x ∈ range (r + 1) ×ˢ range (s + 1), X ^ (p * x.1 + q * x.2) -
        ∑ x ∈ Ico (r + 1) q ×ˢ Ico (s + 1) p, X ^ (p * x.1 + q * x.2) by
    simpa only [map_mul, map_sub, map_pow, map_sum, coe_mapRingHom, map_X, map_cyclotomic] using
      congrArg (mapRingHom (Int.castRingHom R)) h
  have hrq : r < q := Nat.lt_of_mul_add_mul_le_sub_one_mul_sub_one (r := s) hq.pos hp.pos
    (by rw [Nat.mul_comm (q - 1), Nat.add_comm]; exact hrs.ge)
  have hsp : s < p := Nat.lt_of_mul_add_mul_le_sub_one_mul_sub_one hp.pos hq.pos hrs.ge
  -- `r p + s q + p + q = p q + 1`, so `p ≠ q`
  have key : p * (r + 1) + q * (s + 1) = p * q + 1 := by
    zify [hp.one_le, hq.one_le] at hrs ⊢
    linear_combination -hrs
  have hpq : p ≠ q := by
    intro h
    rw [← h] at key
    have hdvd : p ∣ p * p + 1 := by rw [← key]; exact ⟨r + 1 + (s + 1), by ring⟩
    exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right p p)).mp hdvd))
  have hprod (a b : Finset ℕ) : ∑ x ∈ a ×ˢ b, (X : ℤ[X]) ^ (p * x.1 + q * x.2) =
      (∑ i ∈ a, (X ^ p) ^ i) * ∑ j ∈ b, (X ^ q) ^ j := by
    simp only [sum_mul_sum, sum_product, pow_add, pow_mul]
  rw [hprod, hprod, ← sub_eq_zero,
    ← ((monic_X_pow_sub_one hp.ne_zero).mul (monic_X_pow_sub_one hq.ne_zero)).mul_left_eq_zero_iff]
  have hΦ := cyclotomic_mul_mul_X_pow_sub_one hp hq hpq ℤ
  have h1 := geom_sum_mul (X ^ p : ℤ[X]) (r + 1)
  have h2 := geom_sum_mul (X ^ q : ℤ[X]) (s + 1)
  have h3 := geom_sum_Ico_mul (X ^ p : ℤ[X]) (show r + 1 ≤ q by omega)
  have h4 := geom_sum_Ico_mul (X ^ q : ℤ[X]) (show s + 1 ≤ p by omega)
  have h5 : ((X : ℤ[X]) ^ p) ^ q = X ^ (p * q) := (pow_mul _ _ _).symm
  have h6 : ((X : ℤ[X]) ^ q) ^ p = X ^ (p * q) := by rw [← pow_mul, mul_comm]
  have h7 : ((X : ℤ[X]) ^ p) ^ (r + 1) * (X ^ q) ^ (s + 1) = X ^ (p * q) * X := by
    rw [← pow_mul, ← pow_mul, ← pow_add, key, pow_succ]
  set N : ℤ[X] := X ^ (p * q)
  set a : ℤ[X] := (X ^ p) ^ (r + 1)
  set b : ℤ[X] := (X ^ q) ^ (s + 1)
  -- after multiplication by `(X^p - 1)(X^q - 1)`, the geometric sums and the product formula
  -- reduce both sides to the same polynomial
  linear_combination N * hΦ - N * ((∑ j ∈ range (s + 1), (X ^ q) ^ j) * (X ^ q - 1)) * h1 -
    N * (a - 1) * h2 + (∑ j ∈ Ico (s + 1) p, (X ^ q) ^ j) * (X ^ q - 1) * h3 +
    ((X ^ p) ^ q - a) * h4 + ((X ^ q) ^ p - b) * h5 + (N - a) * h6 - (N - 1) * h7

/-- **Migotti's theorem**: for primes `p` and `q`, every coefficient of `Φ_{pq}` lies in
`{-1, 0, 1}`. -/
theorem coeff_cyclotomic_mul_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (i : ℕ) :
    (cyclotomic (p * q) ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases eq_or_ne p q with rfl | hpq
  · -- `Φ_{p²}(X) = Φ_p(X^p)` and `Φ_p = 1 + X + ... + X^(p - 1)`
    have : Fact p.Prime := ⟨hp⟩
    rw [← cyclotomic_expand_eq_cyclotomic hp dvd_rfl, coeff_expand hp.pos, cyclotomic_prime,
      coeff_sum_X_pow]
    split_ifs <;> simp
  have hcop := (Nat.coprime_primes hp hq).mpr hpq
  obtain ⟨r, s, hrs⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le p q ((p - 1) * (q - 1))
    (by simp [hcop.gcd_eq_one]) (by simp [Nat.pred_eq_sub_one])
  have hsp : s < p := Nat.lt_of_mul_add_mul_le_sub_one_mul_sub_one hp.pos hq.pos hrs.le
  -- the exponents `p i + q j` with `j < p` are pairwise distinct
  have hdist : ∀ t : Finset (ℕ × ℕ), (∀ x ∈ t, x.2 < p) → ∀ n,
      (∑ x ∈ t, (X : ℤ[X]) ^ (p * x.1 + q * x.2)).coeff n ∈ ({0, 1} : Set ℤ) := by
    intro t ht n
    have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ p * x.1 + q * x.2) t := fun x hx y hy hxy ↦ by
      obtain ⟨h1, h2⟩ := hcop.eq_and_eq_of_mul_add_mul_eq (ht x hx) (ht y hy) hxy
      exact Prod.ext h1 h2
    have himg : ∑ x ∈ t, (X : ℤ[X]) ^ (p * x.1 + q * x.2) =
        ∑ e ∈ t.image fun x : ℕ × ℕ ↦ p * x.1 + q * x.2, X ^ e :=
      (sum_image (f := fun e ↦ (X : ℤ[X]) ^ e) hinj).symm
    rw [himg, coeff_sum_X_pow]
    split_ifs <;> simp
  have hA := hdist (range (r + 1) ×ˢ range (s + 1))
    (fun x hx ↦ by simp only [mem_product, mem_range] at hx; omega) i
  have hB := hdist (Ico (r + 1) q ×ˢ Ico (s + 1) p)
    (fun x hx ↦ by simp only [mem_product, mem_Ico] at hx; omega) (i + p * q)
  have h := congrArg (fun f : ℤ[X] ↦ f.coeff (i + p * q))
    (X_pow_mul_cyclotomic_mul_eq_sub hp hq hrs.symm ℤ)
  simp only [coeff_sub, coeff_X_pow_mul] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB ⊢
  omega

end Polynomial
