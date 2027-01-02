/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Multivariate polynomials over a domain and over its fraction field

Let `R` be a domain with fraction field `E`. A nonzero polynomial over `E` in any family of
variables becomes, after multiplication by a common denominator of its coefficients, a nonzero
polynomial over `R` with the same zero locus on `R`-points
(`MvPolynomial.exists_ne_zero_eval_algebraMap_eq_zero_iff_eval_eq_zero`).

Conversely, a nonconstant prime polynomial over `R` stays prime over `E`, and over every
localization of `R` at a set of nonzero elements (`MvPolynomial.prime_map_algebraMap`). Over a
unique factorization domain this is Gauss's lemma for irreducible polynomials that are not constant.

For polynomials over a multivariate polynomial ring,
`Submonoid.exists_polynomial_mvPolynomial_map_eq_smul` clears denominators
in a localization.
`Polynomial.exists_mem_nonZeroDivisors_map_eval_eq_C_mul`
gives the identity at integral points with a denominator in the non-zero-divisors.
-/

public section

open Set

namespace MvPolynomial

variable (R : Type*) {E ι : Type*} [CommRing R] [IsDomain R] [Field E] [Algebra R E]
  [IsFractionRing R E]

/-- **Clearing denominators.** A nonzero polynomial over the fraction field `E` of a domain `R`
has a nonzero multiple over `R` with the same zero locus on `R`-points. -/
theorem exists_ne_zero_eval_algebraMap_eq_zero_iff_eval_eq_zero (P : MvPolynomial ι E)
    (hP : P ≠ 0) :
    ∃ Q : MvPolynomial ι R, Q ≠ 0 ∧
      ∀ x : ι → R, eval (algebraMap R E ∘ x) P = 0 ↔ eval x Q = 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) P.coeffs
  have hb0 : algebraMap R E b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.prop
  obtain ⟨Q, hQ⟩ : C (algebraMap R E b) * P ∈ range (map (algebraMap R E)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, hm, rfl⟩ := mem_coeffs_iff.1 hc
    rw [mem_support_iff, coeff_C_mul] at hm
    rw [coeff_C_mul]
    obtain ⟨a, ha⟩ := hb _ (coeff_mem_coeffs m (right_ne_zero_of_mul hm))
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  refine ⟨Q, fun h ↦ ?_, fun x ↦ ?_⟩
  · rw [h, map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hQ
    exact hQ.elim hb0 hP
  · have := congrArg (eval (algebraMap R E ∘ x)) hQ
    have h2 : eval₂ (algebraMap R E) (algebraMap R E ∘ x) Q = algebraMap R E (eval x Q) := by
      rw [eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
    rw [eval_map, h2, eval_mul, eval_C] at this
    rw [← mul_eq_zero_iff_left hb0, ← this, FaithfulSMul.algebraMap_eq_zero_iff]

attribute [local instance] algebraMvPolynomial in
/-- **Gauss's lemma for prime polynomials in several variables.** Let `S` be the localization of a
domain `A` at a set `M` of nonzero elements, for example the fraction field of `A`. A prime
polynomial over `A` that is not constant stays prime over `S`. -/
theorem prime_map_algebraMap {A S : Type*} [CommRing A] [IsDomain A] [CommRing S] [Algebra A S]
    {M : Submonoid A} [IsLocalization M S] (hM : M ≤ nonZeroDivisors A) {F : MvPolynomial ι A}
    (hF : Prime F) (hF0 : F.totalDegree ≠ 0) : Prime (map (algebraMap A S) F) := by
  have hinj : Function.Injective (algebraMap A S) := IsLocalization.injective S hM
  rw [← Ideal.span_singleton_prime ((map_ne_zero_iff _ (map_injective _ hinj)).mpr hF.ne_zero),
    ← algebraMap_def, ← Set.image_singleton, ← Ideal.map_span]
  refine IsLocalization.isPrime_of_isPrime_disjoint (M.map C) _ _
    ((Ideal.span_singleton_prime hF.ne_zero).mpr hF) (Set.disjoint_left.mpr ?_)
  rintro _ ⟨m, hm, rfl⟩ hFm
  -- A divisor of a nonzero constant is constant.
  have hm0 : (C m : MvPolynomial ι A) ≠ 0 := C_ne_zero.mpr (nonZeroDivisors.ne_zero (hM hm))
  have := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp hFm) hm0
  rw [totalDegree_C] at this
  exact hF0 (Nat.le_zero.mp this)

end MvPolynomial

open Polynomial
open scoped nonZeroDivisors

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Clear all denominators in a polynomial over a multivariate polynomial ring by multiplying
by one element of the localizing submonoid. -/
theorem Submonoid.exists_polynomial_mvPolynomial_map_eq_smul {A S σ : Type*}
    [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
    (P : (MvPolynomial σ S)[X]) :
    ∃ (b : M) (Q : (MvPolynomial σ A)[X]), Q.map (MvPolynomial.map (algebraMap A S)) =
      (b : A) • P := by
  obtain ⟨_, ⟨b, hb, rfl⟩, hQ⟩ := IsLocalization.integerNormalization_spec
    (M.map (MvPolynomial.C (σ := σ))) P
  refine ⟨⟨b, hb⟩, IsLocalization.integerNormalization (M.map (MvPolynomial.C (σ := σ))) P, ?_⟩
  rw [← MvPolynomial.algebraMap_def, hQ]
  simp only [MvPolynomial.C_eq_algebraMap, IsScalarTower.algebraMap_smul]

/-- Clearing denominators in a polynomial `H` over `K[T_σ]`, where `K` is the total ring of
fractions of `O`. There are `c ∈ O⁰` and a single polynomial `G ∈ O[T_σ][Y]` such that
`G(t, Y) = c H(t, Y)` in `K[Y]` for every `t ∈ O^σ`. -/
theorem Polynomial.exists_mem_nonZeroDivisors_map_eval_eq_C_mul (O : Type*) {K σ : Type*}
    [CommRing O] [CommRing K] [Algebra O K] [IsFractionRing O K] (H : (MvPolynomial σ K)[X]) :
    ∃ c ∈ O⁰, ∃ G : (MvPolynomial σ O)[X], ∀ t : σ → O,
      (G.map (MvPolynomial.eval t)).map (algebraMap O K) =
        C (algebraMap O K c) * H.map (MvPolynomial.eval fun i ↦ algebraMap O K (t i)) := by
  obtain ⟨c, G, hG⟩ := O⁰.exists_polynomial_mvPolynomial_map_eq_smul H
  refine ⟨c, c.property, G, fun t ↦ ?_⟩
  have h := congrArg (map (MvPolynomial.eval fun i ↦ algebraMap O K (t i))) hG
  rw [Polynomial.map_map] at h
  rw [Polynomial.map_map]
  convert h using 1
  · congr 1
    ext <;> simp
  · rw [Algebra.smul_def, Polynomial.map_mul]
    simp
