/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.Groebner.ProductCriterion

/-!
# Quotients by separate equations of the form Xᵢⁿⁱ = cᵢ

The equations have pairwise coprime leading monomials, so the quotient has a basis consisting
of the monomials with exponent in each variable less than its prescribed power. A family of
solutions in an algebra gives a presentation of that algebra whenever the corresponding
monomials in the solutions form a basis.

The standard monomial description and quotient basis extend the pure-power constructions
`MonomialOrder.standardMonomials_span_range_X_pow` and `TauCeti.basisQuotientSpanRangeXPow`
in `Groebner/PurePower.lean`.
-/

public section

open MvPolynomial

namespace MonomialOrder

variable {ι R : Type*} [CommRing R]
  (m : MonomialOrder ι) {n : ι → ℕ} (hn : ∀ i, n i ≠ 0) (c : ι → R)

include hn in
private theorem isUnit_leadingCoeff_X_pow_sub_C :
    ∀ f ∈ Set.range (fun i ↦ X i ^ n i - C (c i)), f ≠ 0 →
      IsUnit (m.leadingCoeff f) := by
  rintro _ ⟨i, rfl⟩ -
  exact (m.monic_X_pow_sub_C (hn i) i (c i)).isUnit_leadingCoeff

include hn in
/-- The binomials `X i ^ n i - C (c i)` with positive exponents form a Gröbner basis for
every monomial order. -/
theorem isGroebnerBasis_range_X_pow_sub_C :
    m.IsGroebnerBasis (Set.range (fun i ↦ X i ^ n i - C (c i)))
      (Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i)))) := by
  classical
  refine m.isGroebnerBasis_span_of_pairwise_degree_inf_degree_eq_zero
    (m.isUnit_leadingCoeff_X_pow_sub_C hn c) ?_
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro f _ g _ hfg
    exact (hfg (Subsingleton.elim f g)).elim
  · apply Pairwise.range_pairwise
    intro i j hij
    dsimp only [Function.onFun]
    rw [m.degree_X_pow_sub_C, m.degree_X_pow_sub_C]
    exact (Finsupp.disjoint_iff.mpr
      ((Finsupp.support_single_disjoint (hn i) (hn j)).mpr hij)).eq_bot

variable [Nontrivial R]
include hn in
/-- A standard monomial for these equations has exponent strictly less than `n i`
in every variable `i`. -/
@[simp]
theorem standardMonomials_span_range_X_pow_sub_C :
    m.standardMonomials (Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i)))) =
      {d | ∀ i, d i < n i} := by
  ext d
  simp [(m.isGroebnerBasis_range_X_pow_sub_C hn c).mem_standardMonomials_iff,
    (m.monic_X_pow_sub_C (hn _) _ _).ne_zero]

end MonomialOrder

namespace TauCeti

variable {ι R : Type*} [CommRing R] {n : ι → ℕ}
  (hn : ∀ i, n i ≠ 0) (c : ι → R)

include hn in
/-- The bounded monomials give a basis of the quotient by the separate power equations. -/
noncomputable def basisQuotientSpanRangeXPowSubC :
    Module.Basis {d : ι →₀ ℕ // ∀ i, d i < n i} R
      (MvPolynomial ι R ⧸ Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i)))) := by
  classical
  exact if hR : Nontrivial R then
    letI := (exists_wellFoundedGT ι).choose
    haveI := (exists_wellFoundedGT ι).choose_spec
    ((MonomialOrder.lex.isGroebnerBasis_range_X_pow_sub_C hn c).basisQuotient
      (MonomialOrder.lex.isUnit_leadingCoeff_X_pow_sub_C hn c)).reindex
        (Equiv.subtypeEquivRight
          (Set.ext_iff.1 (MonomialOrder.lex.standardMonomials_span_range_X_pow_sub_C hn c)))
  else
    haveI := not_nontrivial_iff_subsingleton.mp hR
    .ofRepr (Module.subsingletonEquiv R _ _)

/-- The basis vector at a bounded exponent vector is the class of its monomial. -/
@[simp]
theorem basisQuotientSpanRangeXPowSubC_apply (d : {d : ι →₀ ℕ // ∀ i, d i < n i}) :
    basisQuotientSpanRangeXPowSubC hn c d =
      Ideal.Quotient.mk (Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i))))
        (monomial (d : ι →₀ ℕ) 1) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · simp [basisQuotientSpanRangeXPowSubC, hR]

/-- The coordinates of a quotient class are the coefficients of a remainder of its representative
on division by the separate power equations, for any monomial order. -/
theorem basisQuotientSpanRangeXPowSubC_repr_mk_of_isRemainder
    {m : MonomialOrder ι} {f r : MvPolynomial ι R}
    (hr : m.IsRemainder f (Set.range (fun i ↦ X i ^ n i - C (c i))) r)
    (d : {d : ι →₀ ℕ // ∀ i, d i < n i}) :
    (basisQuotientSpanRangeXPowSubC hn c).repr (Ideal.Quotient.mk _ f) d = r.coeff d := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · let := (exists_wellFoundedGT ι).choose
    have := (exists_wellFoundedGT ι).choose_spec
    have hs := (m.isGroebnerBasis_range_X_pow_sub_C hn c).mem_restrictSupport_of_isRemainder hr
    rw [m.standardMonomials_span_range_X_pow_sub_C hn c] at hs
    have he := ((MonomialOrder.lex.isGroebnerBasis_range_X_pow_sub_C hn c).normalForm_eq_iff
      (MonomialOrder.lex.isUnit_leadingCoeff_X_pow_sub_C hn c)).2
      ⟨by rwa [MonomialOrder.lex.standardMonomials_span_range_X_pow_sub_C hn c], hr.sub_mem_span⟩
    simp [basisQuotientSpanRangeXPowSubC, hR, he]

include hn in
/-- Solutions of the separate power equations give an algebra presentation if their bounded
monomials form a basis. The presentation evaluates each variable at the corresponding solution. -/
theorem exists_algEquiv_quotient_span_range_X_pow_sub_C
    {A : Type*} [CommRing A] [Algebra R A] (x : ι → A)
    (hx : ∀ i, x i ^ n i = algebraMap R A (c i))
    (b : Module.Basis {d : ι →₀ ℕ // ∀ i, d i < n i} R A)
    (hb : ∀ d, b d = (d : ι →₀ ℕ).prod (fun i k ↦ x i ^ k)) :
    ∃ e : (MvPolynomial ι R ⧸ Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i)))) ≃ₐ[R] A,
      ∀ i, e (Ideal.Quotient.mk _ (X i)) = x i := by
  let I : Ideal (MvPolynomial ι R) := Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i)))
  have hI : I ≤ RingHom.ker (↑(aeval (R := R) x) : MvPolynomial ι R →+* A) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker, hx]
  have hzero : ∀ q ∈ I, aeval x q = 0 := fun _ hq ↦ RingHom.mem_ker.mp (hI hq)
  let f : (MvPolynomial ι R ⧸ I) →ₐ[R] A := Ideal.Quotient.liftₐ I (aeval x) hzero
  have heval (q : MvPolynomial ι R) : f (Ideal.Quotient.mk I q) = aeval x q := by
    dsimp only [f]
    rw [Ideal.Quotient.liftₐ_apply]
    exact Ideal.Quotient.lift_mk I (aeval x).toRingHom hzero
  let b₀ := basisQuotientSpanRangeXPowSubC hn c
  have he : f.toLinearMap ∘ b₀ = b := by
    funext d
    rw [Function.comp_apply, AlgHom.toLinearMap_apply, basisQuotientSpanRangeXPowSubC_apply,
      heval, hb]
    simp [aeval_monomial]
  have hbij : Function.Bijective f := by
    refine LinearMap.bijective_of_linearIndependent_of_span_eq_top (f := f.toLinearMap) b₀.span_eq
      ?_ ?_ <;> rw [he]
    · exact b.linearIndependent
    · exact b.span_eq
  exact ⟨AlgEquiv.ofBijective f hbij, fun i ↦ (heval (X i)).trans (aeval_X x i)⟩

end TauCeti
