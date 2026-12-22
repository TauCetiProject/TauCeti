/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.RingTheory.Ideal.IntegralClosure

/-!
# Integral closure of an ideal modulo the minimal primes

Membership in the integral closure `I‾` of an ideal `I` of a commutative ring `R` can be tested
modulo the minimal primes of `R`: `x ∈ I‾` if and only if, for every minimal prime `P`, the class
of `x` lies in the integral closure of the image of `I` in the domain `R ⧸ P`
(`Ideal.mem_integralClosure_iff_forall_minimalPrimes`). This reduces many questions about integral
closures of ideals to domains, for instance to complete local domains when `R` is a reduced
complete local ring.

Along the way, integrality over the image of `I` under a surjective ring homomorphism `f`, such
as the projection to a quotient `R ⧸ P`, is described by equations over `I` holding modulo the
kernel (`Ideal.apply_mem_integralClosure_map_iff`): `f x` lies in the integral closure of
`I.map f` exactly when `f (x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d) = 0` for some `d` and some
`aᵢ ∈ I ^ i`.

## Method

The values `x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d` with `aᵢ ∈ I ^ i` form a submonoid of `R`: the
product of two such equations, of degrees `d` and `e`, is an equation of degree `d + e` whose
coefficient of `X ^ k` lies in `I ^ (d + e - k)`. The element `x` is integral over `I` exactly
when `0` is one of these values. If it is not, `Ideal.exists_le_prime_disjoint` supplies a prime
avoiding all of them, and that prime contains a minimal prime `P`; the class of `x` modulo `P` is
then not integral over the image of `I`.

## Main results

* `Ideal.apply_mem_integralClosure_map_iff`: for a surjective ring homomorphism `f`, `f x` is
  integral over `I.map f` if and only if `x` satisfies an equation of integral dependence over `I`
  modulo the kernel of `f`.
* `Ideal.mem_integralClosure_iff_forall_minimalPrimes`: `x ∈ I‾` if and only if the class of `x`
  is integral over the image of `I` modulo every minimal prime.
* `Ideal.integralClosure_eq_iInf_minimalPrimes`: the same statement as an equality of ideals.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Proposition 1.1.5 (2).

The submonoid argument is the one of `TauCeti.isIntegral_of_forall_isMinimalPrime`, which tests
integrality of an element over a subring modulo the minimal primes, here run with equations whose
coefficients lie in the powers of an ideal.
-/

public section

open Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] {I : Ideal R} {x : R}

/-- The product of two monic polynomials whose coefficient of `X ^ i` lies in
`I ^ (natDegree - i)` is again such a polynomial. -/
private theorem coeff_mul_mem_pow_natDegree_sub {p q : R[X]} (hp : p.Monic) (hq : q.Monic)
    (hpI : ∀ i, p.coeff i ∈ I ^ (p.natDegree - i))
    (hqI : ∀ i, q.coeff i ∈ I ^ (q.natDegree - i)) (k : ℕ) :
    (p * q).coeff k ∈ I ^ ((p * q).natDegree - k) := by
  rw [hp.natDegree_mul hq, coeff_mul]
  refine Ideal.sum_mem _ fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  -- `(d - i) + (e - j) ≥ d + e - (i + j)`, with truncated subtraction
  refine pow_le_pow_right (n := (p.natDegree - ij.1) + (q.natDegree - ij.2)) (by omega) ?_
  rw [pow_add]
  exact mul_mem_mul (hpI ij.1) (hqI ij.2)

/-- The values `x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d` with `aᵢ ∈ I ^ i`, as a submonoid of `R`: it is
closed under products by `coeff_mul_mem_pow_natDegree_sub`, and `1` is the value of the
polynomial `1`. -/
private def integralValues (I : Ideal R) (x : R) : Submonoid R where
  carrier := {r | ∃ p : R[X], p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧ p.eval x = r}
  mul_mem' := by
    rintro _ _ ⟨p, hp, hpI, rfl⟩ ⟨q, hq, hqI, rfl⟩
    exact ⟨p * q, hp.mul hq, coeff_mul_mem_pow_natDegree_sub hp hq hpI hqI, eval_mul⟩
  one_mem' := ⟨1, monic_one, fun i ↦ by simp, eval_one⟩

/-- Integrality over the image of an ideal under a surjective ring homomorphism `f` is an
equation of integral dependence holding modulo the kernel: `f x` is integral over `I.map f` if
and only if some monic `p` whose coefficient of `X ^ i` lies in `I ^ (natDegree - i)` has
`f (p.eval x) = 0`. -/
theorem apply_mem_integralClosure_map_iff {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) :
    f x ∈ (I.map f).integralClosure ↔
      ∃ p : R[X], p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧ f (p.eval x) = 0 := by
  rw [mem_integralClosure_iff, isIntegralElem_iff]
  constructor
  · rintro ⟨q, hq, hqI, hqx⟩
    cases subsingleton_or_nontrivial R
    · exact ⟨1, monic_one, fun i ↦ by simp, by simp [Subsingleton.elim (eval x 1) 0]⟩
    -- Lift the coefficients of `q` below the leading one to `aᵢ ∈ I ^ (d - i)`.
    set d := q.natDegree
    have hlift (i : ℕ) : ∃ a ∈ I ^ (d - i), f a = q.coeff i := by
      rw [← mem_map_iff_of_surjective f hf, Ideal.map_pow]
      exact hqI i
    choose a ha hfa using hlift
    set r : R[X] := ∑ i ∈ Finset.range d, C (a i) * X ^ i
    have hr (j : ℕ) : r.coeff j = if j < d then a j else 0 := by
      simp [r]
    have hrdeg : r.degree < d :=
      (degree_lt_iff_coeff_zero r d).mpr fun j hj ↦ by simp [hr, not_lt.mpr hj]
    have hpdeg : (X ^ d + r).natDegree = d := by
      rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    refine ⟨X ^ d + r, monic_X_pow_add hrdeg, fun i ↦ ?_, ?_⟩
    · rw [hpdeg, coeff_add, coeff_X_pow, hr]
      rcases lt_trichotomy i d with hi | rfl | hi
      · simpa [hi.ne, hi] using ha i
      · simp
      · simp [hi.ne', hi.not_gt]
    · -- `f` maps `X ^ d + r` to `q`
      have hmap : (X ^ d + r).map f = q := by
        conv_rhs => rw [hq.as_sum]
        simp [r, Polynomial.map_sum, hfa, d]
      rw [← eval₂_hom, ← eval_map, hmap, hqx]
  · rintro ⟨p, hp, hpI, hpx⟩
    cases subsingleton_or_nontrivial S
    · exact isIntegralElem_iff.mp (isIntegralElem_of_subsingleton _ _)
    refine ⟨p.map f, hp.map f, fun i ↦ ?_, ?_⟩
    · rw [coeff_map, hp.natDegree_map, ← Ideal.map_pow]
      exact mem_map_of_mem f (hpI i)
    · rw [eval_map, eval₂_hom, hpx]

/-- Membership in the integral closure of an ideal is tested modulo the minimal primes: `x ∈ I‾` if
and only if, for every minimal prime `P` of `R`, the class of `x` lies in the integral closure of
the image of `I` in `R ⧸ P` (Huneke–Swanson, Proposition 1.1.5 (2)). -/
theorem mem_integralClosure_iff_forall_minimalPrimes :
    x ∈ I.integralClosure ↔
      ∀ P ∈ minimalPrimes R, Quotient.mk P x ∈ (I.map (Quotient.mk P)).integralClosure := by
  refine ⟨fun hx P _ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p, hp, hpI, hpx⟩ := isIntegralElem_iff.mp (mem_integralClosure_iff.mp hx)
    exact (apply_mem_integralClosure_map_iff Quotient.mk_surjective).mpr
      ⟨p, hp, hpI, by rw [hpx, map_zero]⟩
  by_contra hx
  -- `x` is not integral over `I`, so `0` is not a value of an equation over `I`
  have hdisj : Disjoint ((⊥ : Ideal R) : Set R) (integralValues I x) := by
    rw [Set.disjoint_left]
    rintro r hr ⟨p, hp, hpI, hpr⟩
    rw [SetLike.mem_coe, mem_bot] at hr
    exact hx (mem_integralClosure_iff.mpr (isIntegralElem_iff.mpr ⟨p, hp, hpI, hpr.trans hr⟩))
  -- a prime avoiding these values contains a minimal prime `P`
  obtain ⟨J, hJ, -, hJdisj⟩ := (⊥ : Ideal R).exists_le_prime_disjoint _ hdisj
  obtain ⟨P, hP, hPJ⟩ := exists_minimalPrimes_le (bot_le : ⊥ ≤ J)
  -- but modulo `P` some value lies in `P ≤ J`
  obtain ⟨p, hp, hpI, hpx⟩ := (apply_mem_integralClosure_map_iff Quotient.mk_surjective).mp (h P hP)
  exact Set.disjoint_left.mp hJdisj (hPJ (Quotient.eq_zero_iff_mem.mp hpx)) ⟨p, hp, hpI, rfl⟩

/-- The integral closure of an ideal is the intersection, over the minimal primes `P` of `R`, of
the preimages of the integral closures of the images of `I` in `R ⧸ P`. -/
theorem integralClosure_eq_iInf_minimalPrimes (I : Ideal R) :
    I.integralClosure =
      ⨅ P ∈ minimalPrimes R, (I.map (Quotient.mk P)).integralClosure.comap (Quotient.mk P) := by
  ext x
  simp only [mem_iInf, mem_comap]
  exact mem_integralClosure_iff_forall_minimalPrimes

end Ideal

end
