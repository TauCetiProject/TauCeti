/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Discriminants of products of nonmonic polynomials

The discriminant of a product of two positive-degree polynomials over a domain is the
product of their discriminants and the square of their resultant. Unlike the monic
product law, this applies to primitive polynomials over polynomial coefficient rings,
where leading coefficients need not be units.

Positive degrees are essential with the convention `Polynomial.discr_C = 1`: multiplying
by a constant instead obeys the scaling law `Polynomial.discr_C_mul`. Multiplying by `X`
multiplies the discriminant by the square of the constant coefficient
(`Polynomial.discr_X_mul`).

This extends `Polynomial.Monic.discr_mul` and supplies the discriminant identity for
products of primitive basis members in McCallum projection, where the coefficient ring
is a multivariate polynomial ring. `Finset.map_discr_prod_eq` packages its finite-product
consequence for two multiplicative invariants agreeing on discriminants and pairwise resultants.

By the product law, the discriminant of a divisor of a nonzero polynomial divides its discriminant
(`Polynomial.discr_dvd_discr_of_dvd`). Applied to the product of the linear factors of `P`, this
shows that a ring homomorphism that does not kill the discriminant of `P` sends the entries of
`P.roots` to pairwise distinct elements (`Polynomial.nodup_map_roots_of_map_discr_ne_zero`).

## References

* S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*,
  Springer (1998), Section 2 (discriminants and resultants of a polynomial basis).
* The distinctness of the images of the roots is adapted from the Lean formalization
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache-2.0), file `EnumerativeCombinatorics/AlgebraicSeries/Discriminant.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, by Colin Defant.
-/

public section

universe u

namespace Polynomial

/-- The discriminant product law for positive-degree polynomials over an integral domain.
No monicity, separability, or characteristic assumption is required. -/
theorem discr_mul_of_natDegree_pos {R : Type u} [CommRing R] [IsDomain R]
    (f g : R[X]) (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
    (f * g).discr = f.discr * g.discr * (f.resultant g) ^ 2 := by
  -- Normalize over a field, where both leading coefficients can be inverted.
  have field_case {K : Type u} [Field K] (f g : K[X])
      (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
      (f * g).discr = f.discr * g.discr * (f.resultant g) ^ 2 := by
    have hf0 : f ≠ 0 := by rintro rfl; simp at hf
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    let a := f.leadingCoeff
    let b := g.leadingCoeff
    have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr hg0
    let p := f * C a⁻¹
    let q := g * C b⁻¹
    have hp : p.Monic := monic_mul_leadingCoeff_inv hf0
    have hq : q.Monic := monic_mul_leadingCoeff_inv hg0
    have hfp : f = C a * p := by simp [p, mul_left_comm, ← C_mul, ha]
    have hgq : g = C b * q := by simp [q, mul_left_comm, ← C_mul, hb]
    have hpd : p.natDegree = f.natDegree := natDegree_mul_C (inv_ne_zero ha)
    have hqd : q.natDegree = g.natDegree := natDegree_mul_C (inv_ne_zero hb)
    have hprod : f * g = C (a * b) * (p * q) := by rw [hfp, hgq, C_mul]; ring
    have hexpa : 2 * (p.natDegree + q.natDegree) - 2 =
        (2 * p.natDegree - 2) + 2 * q.natDegree := by omega
    have hexpb : 2 * (p.natDegree + q.natDegree) - 2 =
        (2 * q.natDegree - 2) + 2 * p.natDegree := by omega
    rw [hprod, discr_C_mul _ (mul_ne_zero ha hb), hp.natDegree_mul hq,
      hp.discr_mul hq]
    conv_rhs => rw [hfp, hgq]
    rw [discr_C_mul _ ha, discr_C_mul _ hb,
      natDegree_C_mul ha, natDegree_C_mul hb,
      resultant_C_mul_left, resultant_C_mul_right]
    simp only [mul_pow]
    conv_lhs => arg 1; arg 1; rw [hexpa, pow_add]
    conv_lhs => arg 1; arg 2; rw [hexpb, pow_add]
    simp only [← pow_mul]
    ring
  -- The fraction-field embedding preserves degrees, discriminants, and resultants.
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  apply hφ
  have h := field_case (f.map φ) (g.map φ)
    (by simpa only [natDegree_map_eq_of_injective hφ] using hf)
    (by simpa only [natDegree_map_eq_of_injective hφ] using hg)
  simpa only [← Polynomial.map_mul, discr_map_of_natDegree_eq φ
    (natDegree_map_eq_of_injective hφ _), resultant_map_map,
    natDegree_map_eq_of_injective hφ, map_mul, map_pow] using h

/-- Multiplying a positive-degree polynomial over a domain by `X` multiplies its discriminant by
the square of its constant coefficient. -/
theorem discr_X_mul {R : Type u} [CommRing R] [IsDomain R] (f : R[X]) (hf : 0 < f.natDegree) :
    (X * f).discr = f.discr * f.coeff 0 ^ 2 := by
  rw [discr_mul_of_natDegree_pos _ _ (by rw [natDegree_X]; exact one_pos) hf,
    discr_of_degree_eq_one degree_X, natDegree_X, ← pow_one X,
    resultant_X_pow_left _ _ _ le_rfl, pow_one, one_mul]

/-- Over a domain, the discriminant of a divisor of a nonzero polynomial `g` divides the
discriminant of `g`. The zero polynomial is excluded because its discriminant is `1`. -/
theorem discr_dvd_discr_of_dvd {R : Type*} [CommRing R] [IsDomain R] {f g : R[X]} (hfg : f ∣ g)
    (hg : g ≠ 0) : f.discr ∣ g.discr := by
  obtain ⟨q, rfl⟩ := hfg
  rcases f.natDegree.eq_zero_or_pos with hf | hf
  · rw [eq_C_of_natDegree_eq_zero hf, discr_C]
    exact one_dvd _
  rcases q.natDegree.eq_zero_or_pos with hq | hq
  · rw [eq_C_of_natDegree_eq_zero hq] at hg ⊢
    rw [mul_comm, discr_C_mul _ (C_ne_zero.mp (right_ne_zero_of_mul hg))]
    exact dvd_mul_left _ _
  · rw [discr_mul_of_natDegree_pos f q hf hq, mul_assoc]
    exact dvd_mul_right _ _

/-- **Distinct images of roots.** Let `P` be a polynomial over a domain `R` and `φ : R →+* S` a
homomorphism to a commutative ring that does not kill the discriminant of `P`. Then the images
under `φ` of the entries of `P.roots`, the roots of `P` in `R` listed with multiplicity, are
pairwise distinct. In particular, if `P ≠ 0`, every root of `P` in `R` is simple. The leading
coefficient of `P` may be killed by `φ`, and `S` may have zero divisors: it can be `ℤ / p ^ k`. -/
theorem nodup_map_roots_of_map_discr_ne_zero {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (P : R[X]) (φ : R →+* S) (hdisc : φ P.discr ≠ 0) : (P.roots.map φ).Nodup := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  by_contra hnd
  -- The discriminant of `∏ (X - r)` over the roots `r` divides that of `P`, and `φ` kills it.
  have h0 : φ (P.roots.map fun r ↦ X - C r).prod.discr = 0 := by
    rw [← (monic_multisetProd_X_sub_C P.roots).discr_map]
    simpa [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def] using
      Multiset.discr_prod_X_sub_C_eq_zero_of_not_nodup hnd
  exact hdisc (zero_dvd_iff.mp (h0 ▸ _root_.map_dvd φ
    (discr_dvd_discr_of_dvd P.prod_multiset_X_sub_C_dvd hP)))

end Polynomial

namespace Finset

open Polynomial

/-- Two multiplicative invariants that agree on individual discriminants and pairwise
resultants agree on the discriminant of the product. The factors have positive degree but
need not be monic. Empty products and vanishing discriminants or resultants are included. -/
theorem map_discr_prod_eq {R M ι : Type*} [CommRing R] [IsDomain R] [CommMonoid M]
    (s : Finset ι) (f : ι → R[X]) (hdeg : ∀ i ∈ s, 0 < (f i).natDegree)
    (v w : R →* M)
    (hdiscr : ∀ i ∈ s, v (f i).discr = w (f i).discr)
    (hres : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      v ((f i).resultant (f j)) = w ((f i).resultant (f j))) :
    v (∏ i ∈ s, f i).discr = w (∏ i ∈ s, f i).discr := by
  classical
  induction s using Finset.induction with
  | empty => simp only [prod_empty, Polynomial.discr_one, map_one]
  | insert i s hi ih =>
    have hdeg' := fun j hj ↦ hdeg j (mem_insert_of_mem hj)
    have hdiscr' := fun j hj ↦ hdiscr j (mem_insert_of_mem hj)
    have hres' := fun j hj k hk ↦ hres j (mem_insert_of_mem hj) k
      (mem_insert_of_mem hk)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [prod_insert hi, prod_empty, mul_one]
      exact hdiscr i (mem_insert_self i ∅)
    have hne : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ ne_zero_of_natDegree_gt (hdeg' j hj)
    have hproddeg : 0 < (∏ j ∈ s, f j).natDegree := by
      rw [natDegree_prod _ _ hne]
      exact sum_pos (fun j hj ↦ hdeg' j hj) hs
    have hresp : v ((f i).resultant (∏ j ∈ s, f j)) =
        w ((f i).resultant (∏ j ∈ s, f j)) := by
      rw [resultant_prod_right s (f i) f _ le_rfl
        (prod_ne_zero_iff.mpr fun j hj ↦ leadingCoeff_ne_zero.mpr (hne j hj)),
        map_prod, map_prod]
      exact prod_congr rfl fun j hj ↦ hres i (mem_insert_self i s) j
        (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
    rw [prod_insert hi, discr_mul_of_natDegree_pos _ _
      (hdeg i (mem_insert_self i s)) hproddeg]
    simp only [map_mul, map_pow]
    rw [hdiscr i (mem_insert_self i s), ih hdeg' hdiscr' hres', hresp]

end Finset
