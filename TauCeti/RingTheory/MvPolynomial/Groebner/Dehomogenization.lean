/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.MonomialOrder.Homogenization
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
import TauCeti.RingTheory.MvPolynomial.Homogenization

/-!
# Gröbner bases and dehomogenization

Let `m` be a monomial order on the variables `σ`, numbered by `e : σ ≃ Fin n`. In homogeneous
coordinates indexed by `Fin (n + 1)`, the order `m.homogenization e i` compares the exponents of the
original variables by `m` first and then the exponent of the added variable `Xᵢ`. The substitution
`Xᵢ = 1`, followed by the renaming of the variables along `e`, is
`q ↦ rename e.symm (dehomogenize i q)`.

On homogeneous polynomials this substitution preserves leading coefficients and forgets the
exponent of `Xᵢ` in leading exponents. Consequently it sends a Gröbner basis of a homogeneous ideal
`K`, consisting of homogeneous polynomials with unit leading coefficients, to a Gröbner basis of the
dehomogenization of `K`. The coefficients form an arbitrary commutative ring.

## Main statements

* `MonomialOrder.degree_dehomogenize` and `MonomialOrder.leadingCoeff_dehomogenize`: the leading
  exponent and the leading coefficient of the dehomogenization of a homogeneous polynomial.
* `MonomialOrder.IsGroebnerBasis.dehomogenize`: the dehomogenization of a homogeneous Gröbner basis
  is a Gröbner basis.

## References

* Antonio Montes and Michael Wibmer, *Gröbner bases for polynomial systems with parameters*,
  J. Symbolic Comput. 45 (2010), 1391-1425, Lemma 9 and Proposition 10.
* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer, 2015,
  Section 8.4.
-/

public section

open MvPolynomial Finsupp TauCeti
open scoped MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ R : Type*} {n : ℕ}

namespace MonomialOrder

section CommSemiring

variable [CommSemiring R] (m : MonomialOrder σ) (e : σ ≃ Fin n) (i : Fin (n + 1))
  {q : MvPolynomial (Fin (n + 1)) R} {d : ℕ}

/-- The exponent of the original variables, written with the restriction to the retained coordinates
which occurs in `TauCeti.dehomogenize_monomial`. -/
private theorem mapDomain_symm_comp_succAbove (a : Fin (n + 1) →₀ ℕ) :
    (equivFunOnFinite.symm (a ∘ i.succAbove)).mapDomain e.symm = dehomogenizeExponent e i a := by
  ext s
  rw [← e.symm_apply_apply s, mapDomain_apply_of_injective e.symm.injective]
  simp

/-- The dehomogenization of a monomial, in the original variables. -/
private theorem rename_dehomogenize_monomial (a : Fin (n + 1) →₀ ℕ) (r : R) :
    rename e.symm (dehomogenize i (monomial a r)) = monomial (dehomogenizeExponent e i a) r := by
  rw [dehomogenize_monomial, rename_monomial, mapDomain_symm_comp_succAbove]

/-- Every exponent of the dehomogenization comes from an exponent of the polynomial. -/
private theorem exists_mem_support_of_mem_support_dehomogenize {b : σ →₀ ℕ}
    (hb : b ∈ (rename e.symm (dehomogenize i q)).support) :
    ∃ a ∈ q.support, dehomogenizeExponent e i a = b := by
  classical
  by_contra! h
  refine MvPolynomial.mem_support_iff.1 hb ?_
  rw [q.as_sum, map_sum, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [rename_dehomogenize_monomial, coeff_monomial, ite_eq_right (h a ha).symm]

/-- The coefficients of the dehomogenization of a homogeneous polynomial are its coefficients. -/
private theorem coeff_rename_dehomogenize (hq : q.IsHomogeneous d) {a : Fin (n + 1) →₀ ℕ}
    (ha : a.degree = d) :
    (rename e.symm (dehomogenize i q)).coeff (dehomogenizeExponent e i a) = q.coeff a := by
  rw [← mapDomain_symm_comp_succAbove, coeff_rename_mapDomain _ e.symm.injective,
    coeff_dehomogenize_of_isHomogeneous hq i ha]

/-- **The leading exponent of a dehomogenization.** Setting the added variable equal to `1` in a
homogeneous polynomial forgets the exponent of that variable in the leading exponent. -/
theorem degree_dehomogenize (hq : q.IsHomogeneous d) :
    m.degree (rename e.symm (dehomogenize i q)) =
      dehomogenizeExponent e i ((m.homogenization e i).degree q) := by
  obtain rfl | h0 := eq_or_ne q 0
  · simp
  have hsupp := (m.homogenization e i).degree_mem_support h0
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun b hb ↦ ?_) (m.le_degree ?_))
  · obtain ⟨a, ha, rfl⟩ := exists_mem_support_of_mem_support_dehomogenize e i hb
    exact m.dehomogenizeExponent_le_of_homogenization_le e i
      ((m.homogenization e i).le_degree ha)
  · rw [MvPolynomial.mem_support_iff, coeff_rename_dehomogenize e i hq
      (hq.degree_eq_sum_deg_support hsupp).symm]
    exact MvPolynomial.mem_support_iff.1 hsupp

/-- **The leading coefficient of a dehomogenization.** Setting the added variable equal to `1` in a
homogeneous polynomial preserves the leading coefficient. -/
theorem leadingCoeff_dehomogenize (hq : q.IsHomogeneous d) :
    m.leadingCoeff (rename e.symm (dehomogenize i q)) =
      (m.homogenization e i).leadingCoeff q := by
  obtain rfl | h0 := eq_or_ne q 0
  · simp
  rw [leadingCoeff, degree_dehomogenize m e i hq, leadingCoeff, coeff_rename_dehomogenize e i hq
    (hq.degree_eq_sum_deg_support ((m.homogenization e i).degree_mem_support h0)).symm]

end CommSemiring

section CommRing

variable [CommRing R] {m : MonomialOrder σ} {e : σ ≃ Fin n} {i : Fin (n + 1)}
  {K : Ideal (MvPolynomial (Fin (n + 1)) R)} {H : Set (MvPolynomial (Fin (n + 1)) R)}

/-- **Dehomogenizing a Gröbner basis.** Let `K` be a homogeneous ideal with a Gröbner basis `H` of
homogeneous polynomials with unit leading coefficients. Then the dehomogenizations of the members of
`H` form a Gröbner basis of the dehomogenization of `K`. -/
theorem IsGroebnerBasis.dehomogenize (h : (m.homogenization e i).IsGroebnerBasis H K)
    (hH : ∀ q ∈ H, ∃ d, q.IsHomogeneous d)
    (hu : ∀ q ∈ H, q ≠ 0 → IsUnit ((m.homogenization e i).leadingCoeff q)) :
    m.IsGroebnerBasis ((fun q ↦ rename e.symm (TauCeti.dehomogenize i q)) '' H)
      ((K.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i))).map
        (RingHomClass.toRingHom (rename (R := R) e.symm))) := by
  have hK : K.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) R) := by
    rw [h.ideal_eq_span]
    exact Ideal.homogeneous_span _ _ hH
  rw [isGroebnerBasis_iff_forall_exists_degree_le_degree]
  · refine ⟨Set.image_subset_iff.2 fun q hq ↦
      Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (h.subset hq)), fun f hf hf0 ↦ ?_⟩
    obtain ⟨f', hf', rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (rename_surjective _ e.symm.surjective)).1 hf
    obtain ⟨F, hF, d, hFd, rfl⟩ := Ideal.exists_isHomogeneous_of_mem_map_dehomogenize hK hf'
    have hF0 : F ≠ 0 := by
      rintro rfl
      simp at hf0
    obtain ⟨q, hq, hq0, hle⟩ := h.exists_degree_le_degree hF hF0
    obtain ⟨d', hd'⟩ := hH q hq
    refine ⟨_, Set.mem_image_of_mem _ hq, ?_, ?_⟩
    · exact (map_ne_zero_iff _ (rename_injective _ e.symm.injective)).2
        (dehomogenize_ne_zero_of_isHomogeneous i hd' hq0)
    · exact (degree_dehomogenize m e i hd').trans_le <|
        (dehomogenizeExponent_mono e i hle).trans_eq (degree_dehomogenize m e i hFd).symm
  · rintro _ ⟨q, hq, rfl⟩ hq0
    obtain ⟨d, hd⟩ := hH q hq
    rw [leadingCoeff_dehomogenize m e i hd]
    refine hu q hq ?_
    rintro rfl
    simp at hq0

end CommRing

end MonomialOrder
