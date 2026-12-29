/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.Groebner.ProductCriterion
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Quotients by separate equations of the form Xᵢⁿⁱ = cᵢ

The equations have pairwise coprime leading monomials, so the quotient has a basis consisting
of the monomials with exponent in each variable less than its prescribed power. A family of
solutions in an algebra gives a presentation of that algebra whenever the corresponding
monomials in the solutions form a basis.
-/

public section

open MvPolynomial

namespace MonomialOrder

variable {ι R : Type*} [CommRing R] [Nontrivial R]
  (m : MonomialOrder ι) {n : ι → ℕ} (hn : ∀ i, n i ≠ 0) (c : ι → R)

omit [Nontrivial R] in
include hn in
private theorem isUnit_leadingCoeff_X_pow_sub_C :
    ∀ f ∈ Set.range (fun i ↦ X i ^ n i - C (c i)), f ≠ 0 →
      IsUnit (m.leadingCoeff f) := by
  rintro _ ⟨i, rfl⟩ -
  rw [(m.monic_X_pow_sub_C (hn i) i (c i)).leadingCoeff_eq_one]
  exact isUnit_one

include hn in
/-- The binomials `X i ^ n i - C (c i)` with positive exponents form a Gröbner basis for
every monomial order. -/
theorem isGroebnerBasis_range_X_pow_sub_C :
    m.IsGroebnerBasis (Set.range (fun i ↦ X i ^ n i - C (c i)))
      (Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i)))) := by
  classical
  refine m.isGroebnerBasis_span_of_pairwise_degree_inf_degree_eq_zero
    (m.isUnit_leadingCoeff_X_pow_sub_C hn c) ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  have h : i ≠ j := fun he ↦ hij (by subst j; rfl)
  rw [m.degree_X_pow_sub_C, m.degree_X_pow_sub_C]
  ext k
  by_cases hk : i = k
  · subst k
    simp [Finsupp.inf_apply, Finsupp.single_eq_of_ne h]
  · simp [Finsupp.inf_apply, Finsupp.single_eq_of_ne (Ne.symm hk)]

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

namespace MvPolynomial

variable {ι R : Type*} [CommRing R] [Nontrivial R] {n : ι → ℕ}
  (hn : ∀ i, n i ≠ 0) (c : ι → R)

include hn in
/-- The bounded monomials give a basis of the quotient by the separate power equations. -/
noncomputable def basisQuotientSpanRangeXPowSubC :
    Module.Basis {d : ι →₀ ℕ // ∀ i, d i < n i} R
      (MvPolynomial ι R ⧸ Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i)))) :=
  letI := (exists_wellFoundedGT ι).choose
  haveI := (exists_wellFoundedGT ι).choose_spec
  ((MonomialOrder.lex.isGroebnerBasis_range_X_pow_sub_C hn c).basisQuotient
    (MonomialOrder.lex.isUnit_leadingCoeff_X_pow_sub_C hn c)).reindex
      (Equiv.subtypeEquivRight
        (Set.ext_iff.1 (MonomialOrder.lex.standardMonomials_span_range_X_pow_sub_C hn c)))

/-- The basis vector at a bounded exponent vector is the class of its monomial. -/
@[simp]
theorem basisQuotientSpanRangeXPowSubC_apply (d : {d : ι →₀ ℕ // ∀ i, d i < n i}) :
    basisQuotientSpanRangeXPowSubC hn c d =
      Ideal.Quotient.mk (Ideal.span (Set.range (fun i ↦ X i ^ n i - C (c i))))
        (monomial (d : ι →₀ ℕ) 1) := by
  simp [basisQuotientSpanRangeXPowSubC]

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
  let f : (MvPolynomial ι R ⧸ I) →ₐ[R] A :=
    Ideal.Quotient.liftₐ I (aeval x) (fun _ hf ↦ RingHom.mem_ker.mp (hI hf))
  have heval (q : MvPolynomial ι R) : f (Ideal.Quotient.mk I q) = aeval x q := by
    have hcomp : f.comp (Ideal.Quotient.mkₐ R I) = aeval x :=
      Ideal.Quotient.liftₐ_comp _ _ _
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using DFunLike.congr_fun hcomp q
  let b₀ := basisQuotientSpanRangeXPowSubC hn c
  let e := b₀.equiv b (Equiv.refl _)
  have he : f.toLinearMap = e.toLinearMap := by
    apply b₀.ext
    intro d
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply, hb]
    rw [AlgHom.toLinearMap_apply, basisQuotientSpanRangeXPowSubC_apply, heval]
    simp [aeval_monomial]
  have hbij : Function.Bijective f := by
    rw [← AlgHom.coe_toLinearMap, he, LinearEquiv.coe_toLinearMap]
    exact e.bijective
  exact ⟨AlgEquiv.ofBijective f hbij, fun i ↦ (heval (X i)).trans (aeval_X x i)⟩

end MvPolynomial
