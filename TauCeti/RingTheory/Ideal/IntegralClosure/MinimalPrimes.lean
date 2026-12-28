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
complete Noetherian local ring.

The passage to a quotient `R ⧸ P` uses `Ideal.apply_mem_integralClosure_map_iff`: for a
surjective ring homomorphism `f`, `f x` lies in the integral closure of `I.map f` exactly when
`f (x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d) = 0` for some `d` and some `aᵢ ∈ I ^ i`.

## Method

The values `x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d` with `aᵢ ∈ I ^ i` form a submonoid of `R`: the
product of two such equations, of degrees `d` and `e`, is an equation of degree `d + e` whose
coefficient of `X ^ k` lies in `I ^ (d + e - k)`. The element `x` is integral over `I` exactly
when `0` is one of these values. If it is not, `Ideal.exists_le_prime_disjoint` supplies a prime
avoiding all of them, and that prime contains a minimal prime `P`; the class of `x` modulo `P` is
then not integral over the image of `I`.

## Main results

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

/-- The values `x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d` with `aᵢ ∈ I ^ i`, as a submonoid of `R`: it is
closed under products by `Polynomial.coeff_prod_mem_ideal_pow_tsub`, and `1` is the value of the
polynomial `1`. -/
private def integralValues (I : Ideal R) (x : R) : Submonoid R where
  carrier := {r | ∃ p : R[X], p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧ p.eval x = r}
  mul_mem' := by
    rintro _ _ ⟨p, hp, hpI, rfl⟩ ⟨q, hq, hqI, rfl⟩
    refine ⟨p * q, hp.mul hq, fun k ↦ ?_, eval_mul⟩
    simpa [hp.natDegree_mul hq, Fin.prod_univ_two, Fin.sum_univ_two] using
      coeff_prod_mem_ideal_pow_tsub Finset.univ ![p, q] I ![p.natDegree, q.natDegree]
        (fun i _ ↦ by fin_cases i <;> simp [hpI, hqI]) k
  one_mem' := ⟨1, monic_one, fun i ↦ by simp, eval_one⟩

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
