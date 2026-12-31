/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
public import TauCeti.RingTheory.MvPolynomial.Groebner.Comprehensive.Basis
public import TauCeti.RingTheory.MvPolynomial.Groebner.Division
public import TauCeti.RingTheory.Spectrum.Prime.BasicCondition.Certificate

/-!
# Certificates for the branches of comprehensive Gröbner systems

Let `I = (f₁, …, fᵣ)` be an ideal of `A[σ]` and let `c = (a, s)` be a basic condition on `A`,
presented by finitely many generators of `a`. Its coordinate ring `(A ⧸ a)[1/s]` is the quotient
of `A[z]` by `(a, s z - 1)` (`TauCeti.BasicCondition.presentationEquiv`), so a polynomial over the
coordinate ring is represented by a polynomial over `A[z]`, and equalities of such polynomials are
witnessed by finite combinations of the relations
(`TauCeti.BasicCondition.Presentation.PolynomialEqCertificate`).

A *branch certificate* collects finitely many such witnesses showing that a list `h₁, …, hₙ` of
representatives is a reduced monic Gröbner basis of the extension of `I` to the coordinate ring, and
that polynomials `g₁, …, gₙ` in `I` are numerators of it:

* each `hⱼ` has coefficient `1` at a declared exponent `eⱼ`, vanishing coefficients strictly above
  `eⱼ`, and vanishing coefficients at the other exponents divisible by some `eₖ` with `k ≠ j`; no
  such `eₖ` divides `eⱼ`;
* each `hⱼ` is a combination of the `fᵢ`, and each `fᵢ` is a combination of the `hⱼ`;
* for `j < k` the S-polynomial of `hⱼ` and `hₖ`, computed with the declared exponents, reduces to
  zero by a chain of leading-term reductions (`TauCeti.BasicCondition.Presentation.ReductionChain`);
* each `gⱼ` is an explicit combination of the `fᵢ` whose image on the chart is `s^{nⱼ} hⱼ`.

Checking a certificate over a parameter ring `A = k[u]` amounts to expanding finitely many
polynomial identities over `k` and comparing finitely many exponents. The S-pair condition is
Buchberger's criterion, so a certificate shows that the polynomials `gⱼ` specialize to a Gröbner
basis of the fibre of `I` at every prime of the condition, and along every ring map to a field
satisfying the condition. Branch certificates for finitely many conditions, together with
disjointness and coverage certificates for the conditions, therefore certify a disjoint
comprehensive Gröbner system.

Conversely, a finite reduced monic Gröbner basis on the chart, with numerators in `I`, has a branch
certificate: the reduction chains for its S-polynomials come from the division algorithm, which
terminates. So over a Noetherian ring the disjoint comprehensive Gröbner systems constructed in
`MonomialOrder.GroebnerSystemBranch.exists_disjoint_system` admit certificates.

## Main definitions

* `TauCeti.BasicCondition.Presentation.ReductionChain`: a certified chain of leading-term
  reductions of a polynomial to zero on the chart, by a list with declared leading exponents.
* `TauCeti.BasicCondition.Presentation.BranchCertificate`: a certificate for one branch of a
  comprehensive Gröbner system.
* `TauCeti.BasicCondition.Presentation.BranchCertificate.numerator`: the certified numerators.
* `TauCeti.BasicCondition.Presentation.BranchCertificate.toGroebnerSystemBranch`: the branch of a
  comprehensive Gröbner system that a certificate defines.

## Main statements

* `TauCeti.BasicCondition.Presentation.ReductionChain.isRemainder_zero`: a reduction chain shows
  that `0` is a remainder of the image on the chart.
* `TauCeti.BasicCondition.Presentation.BranchCertificate.isReducedGroebnerBasis`: the certified
  list is a reduced monic Gröbner basis of the extension of `I` to the coordinate ring.
* `TauCeti.BasicCondition.Presentation.BranchCertificate.isGroebnerBasis_fiberIdeal` and
  `TauCeti.BasicCondition.Presentation.BranchCertificate.isGroebnerBasis_map`: the numerators
  specialize to Gröbner bases at the primes and at the field-valued points of the condition.
* `TauCeti.BasicCondition.Presentation.BranchCertificate.isComprehensiveGroebnerBasis_iUnion` and
  `TauCeti.BasicCondition.Presentation.BranchCertificate.existsUnique_isGroebnerBasis_map`:
  certified branches over covering, pairwise disjoint conditions give a comprehensive Gröbner
  basis, and along each ring map to a field exactly one branch applies.
* `TauCeti.BasicCondition.Presentation.ReductionChain.nonempty`: every polynomial whose image on the
  chart lies in the ideal of a monic Gröbner basis has a reduction chain to zero.
* `TauCeti.BasicCondition.Presentation.exists_branchCertificate` and
  `TauCeti.BasicCondition.IsChartNumerators.exists_branchCertificate`: a reduced monic Gröbner basis
  on the chart, with numerators, has a branch certificate.
* `exists_branchCertificate_disjointnessCertificate_coverageCertificate`, in the namespace
  `TauCeti.BasicCondition.Presentation`: over a Noetherian ring, in finitely many variables,
  every finitely generated polynomial ideal has a disjoint comprehensive Gröbner system with
  branch, disjointness and coverage certificates.

## References

* Volker Weispfenning, *Comprehensive Gröbner bases*, J. Symbolic Comput. 14 (1992), 1-29.
* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834 (arXiv:math/0608019v1).
* Antonio Montes and Michael Wibmer, *Gröbner bases for polynomial systems with parameters*,
  J. Symbolic Comput. 45 (2010), 1391-1425.
-/

public section

open MvPolynomial
open scoped MonomialOrder Polynomial

namespace TauCeti.BasicCondition.Presentation

universe u v w

variable {A : Type u} {σ : Type v} [CommRing A] [DecidableEq σ] {m : MonomialOrder σ}

section Branch

variable {ι : Type*} [Fintype ι] {P : Presentation A ι}

omit [DecidableEq σ] in
/-- A coefficient of a polynomial over `A[z]` maps to zero on the chart if it has a combination
whenever it is nonzero. -/
private theorem coeff_map_presentationHom_eq_zero {f : MvPolynomial σ A[X]} {β : σ →₀ ℕ}
    (h : β ∈ f.support → P.Combination (f.coeff β)) :
    (map P.toBasicCondition.presentationHom f).coeff β = 0 := by
  rw [coeff_map]
  by_cases hβ : β ∈ f.support
  · exact (h hβ).presentationHom_eq_zero
  · rw [notMem_support_iff.1 hβ, map_zero]

omit [DecidableEq σ] in
/-- If the images of `f` and `g` along `ψ` are monic with leading exponents `e₁` and `e₂`, then
the image of `x^(e₂ - e₁) f - x^(e₁ - e₂) g` is the S-polynomial of the images. -/
private theorem map_monomial_mul_sub_monomial_mul {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) {f g : MvPolynomial σ R} {e₁ e₂ : σ →₀ ℕ} (hf : m.Monic (map ψ f))
    (hg : m.Monic (map ψ g)) (hf' : m.degree (map ψ f) = e₁) (hg' : m.degree (map ψ g) = e₂) :
    map ψ (monomial (e₂ - e₁) 1 * f - monomial (e₁ - e₂) 1 * g) =
      m.sPolynomial (map ψ f) (map ψ g) := by
  rw [MonomialOrder.sPolynomial, hf.leadingCoeff_eq_one, hg.leadingCoeff_eq_one, hf', hg',
    map_sub, map_mul, map_mul, map_monomial, map_monomial, map_one]

/-! ### Reduction chains -/

section ReductionChain

variable {J : Type w}

variable (P m) in
/-- A *reduction chain to zero* of a polynomial `f` over `A[z]`, with respect to a list `H` of
polynomials over `A[z]` with declared leading exponents `e`. A step chooses an exponent `α`, with a
combination certifying that each coefficient of `f` strictly above `α` vanishes on the chart, and an
index `j` with `eⱼ ≤ α`; it replaces `f` by `f - f_α x^(α - eⱼ) Hⱼ`, where `f_α` is the coefficient
of `f` at `α`. The chain ends at a polynomial with a certificate that it vanishes on the chart.

On the chart, a step is a leading-term reduction by the image of `Hⱼ` when `f_α` does not vanish
there, and the identity otherwise. So when the images of the `Hⱼ` are monic with leading exponents
`eⱼ`, a reduction chain shows that `0` is a remainder of the image of `f`
(`TauCeti.BasicCondition.Presentation.ReductionChain.isRemainder_zero`). -/
inductive ReductionChain (e : J → σ →₀ ℕ) (H : J → MvPolynomial σ A[X]) :
    MvPolynomial σ A[X] → Type _
  /-- The end of the chain: a certificate that `f` vanishes on the chart. -/
  | zero {f : MvPolynomial σ A[X]} (certificate : P.PolynomialEqCertificate f 0) :
      ReductionChain e H f
  /-- A reduction step at the exponent `α` by the polynomial `Hⱼ`, followed by a chain for the
  result. -/
  | step {f : MvPolynomial σ A[X]} (α : σ →₀ ℕ) (j : J) (le : e j ≤ α)
      (combination : ∀ β ∈ f.support, α ≺[m] β → P.Combination (f.coeff β))
      (next : ReductionChain e H (f - monomial (α - e j) (f.coeff α) * H j)) :
      ReductionChain e H f

/-- **Soundness of reduction chains.** If the images of the `Hⱼ` on the chart are monic with
leading exponents `eⱼ`, then a reduction chain of `f` shows that `0` is a remainder of the image of
`f` on division by the images of the `Hⱼ`. -/
theorem ReductionChain.isRemainder_zero {e : J → σ →₀ ℕ} {H : J → MvPolynomial σ A[X]}
    {f : MvPolynomial σ A[X]} (c : P.ReductionChain m e H f)
    (hmonic : ∀ j, m.Monic (map P.toBasicCondition.presentationHom (H j)))
    (hdeg : ∀ j, m.degree (map P.toBasicCondition.presentationHom (H j)) = e j) :
    m.IsRemainder (map P.toBasicCondition.presentationHom f)
      (Set.range fun j ↦ map P.toBasicCondition.presentationHom (H j)) 0 := by
  refine m.isRemainder_of_reflTransGen_divisionStep ?_
  induction c with
  | zero w =>
    rw [w.map_eq, map_zero]
  | @step f α j hle hc next ih =>
    set φ := P.toBasicCondition.presentationHom
    -- On the chart the step subtracts `(φ f)_α x^(α - deg (φ Hⱼ)) φ Hⱼ` from `φ f`.
    have hnext : map φ (f - monomial (α - e j) (f.coeff α) * H j) =
        map φ f - monomial (α - m.degree (map φ (H j))) ((map φ f).coeff α) * map φ (H j) := by
      rw [hdeg, map_sub, map_mul, map_monomial, coeff_map]
    have habove (β : σ →₀ ℕ) (hβ : α ≺[m] β) : (map φ f).coeff β = 0 :=
      coeff_map_presentationHom_eq_zero fun hf ↦ hc β hf hβ
    rw [hnext] at ih
    by_cases hα : (map φ f).coeff α = 0
    · simpa [hα] using ih
    · exact ih.tail (MonomialOrder.divisionStep_sub_monomial_mul ⟨j, rfl⟩ (hmonic j) (hdeg j ▸ hle)
        hα habove)

/-- **Existence of reduction chains.** Let `H` be a family over `A[z]` whose images on the chart are
monic with leading exponents `e` and form a Gröbner basis of an ideal `Q`. Then every polynomial
over `A[z]` whose image on the chart lies in `Q` has a reduction chain to zero. -/
theorem ReductionChain.nonempty {e : J → σ →₀ ℕ}
    {H : J → MvPolynomial σ A[X]} {Q : Ideal (MvPolynomial σ P.toBasicCondition.coordinateRing)}
    (hQ : m.IsGroebnerBasis (Set.range fun j ↦ map P.toBasicCondition.presentationHom (H j)) Q)
    (hmonic : ∀ j, m.Monic (map P.toBasicCondition.presentationHom (H j)))
    (hdeg : ∀ j, m.degree (map P.toBasicCondition.presentationHom (H j)) = e j)
    {f : MvPolynomial σ A[X]} (hf : map P.toBasicCondition.presentationHom f ∈ Q) :
    Nonempty (P.ReductionChain m e H f) := by
  set φ := P.toBasicCondition.presentationHom
  -- Strong induction on the leading exponent of the image of `f` on the chart.
  induction hd : m.toWithBotSyn (m.withBotDegree (map φ f)) using WellFoundedLT.induction
    generalizing f with
  | ind d ih =>
  by_cases h0 : map φ f = 0
  · exact ⟨.zero (nonempty_polynomialEqCertificate_iff.2 (by rw [h0, map_zero])).some⟩
  -- Reduce the leading term of the image by a basis element whose leading monomial divides it.
  obtain ⟨_, ⟨j, rfl⟩, -, hle⟩ := hQ.exists_degree_le_degree hf h0
  set α := m.degree (map φ f)
  have habove (β : σ →₀ ℕ) (hβ : α ≺[m] β) : (map φ f).coeff β = 0 := m.coeff_eq_zero_of_lt hβ
  have hstep := MonomialOrder.divisionStep_sub_monomial_mul (r := 0)
    (Set.mem_range_self (f := fun j ↦ map φ (H j)) j) (hmonic j) hle
    (m.coeff_degree_ne_zero_iff.2 h0) habove
  have hnext : map φ (f - monomial (α - e j) (f.coeff α) * H j) =
      map φ f - monomial (α - m.degree (map φ (H j))) ((map φ f).coeff α) * map φ (H j) := by
    rw [hdeg, map_sub, map_mul, map_monomial, coeff_map]
  obtain ⟨c⟩ := ih _ (by rw [← hd, hnext]; exact hstep.withBotDegree_fst_lt) (by
    rw [hnext]
    exact sub_mem hf (Q.mul_mem_left _ (hQ.subset ⟨j, rfl⟩))) rfl
  refine ⟨.step α j (hdeg j ▸ hle) (fun β _ hβ ↦ ?_) c⟩
  exact (nonempty_combination_iff_presentationHom_eq_zero.2
    (by rw [← coeff_map]; exact habove β hβ)).some

end ReductionChain

/-! ### Branch certificates -/

variable (P m) in
/-- A *branch certificate* for the ideal generated by `F : κ → A[σ]` on the presented condition `P`.
It consists of polynomials `hⱼ` over `A[z]`, indexed by a finite linearly ordered type, with
declared leading exponents `eⱼ`, together with witnesses that on the chart

* `hⱼ` has coefficient `1` at `eⱼ` and coefficient `0` at every exponent above `eⱼ`, and at every
  exponent other than `eⱼ` divisible by some `eₖ` with `k ≠ j`; no such `eₖ` divides `eⱼ`;
* each `hⱼ` is a combination of the `F i` and each `F i` is a combination of the `hⱼ`;
* for `j < k` the S-polynomial `x^(eₖ - eⱼ) hⱼ - x^(eⱼ - eₖ) hₖ` reduces to zero;
* the numerator `gⱼ = ∑ i, qⱼᵢ F i` maps to `s^{nⱼ} hⱼ`, where `s` is the inequation of `P`.

The certificate shows that the images of the `hⱼ` form a reduced monic Gröbner basis on the chart
(`TauCeti.BasicCondition.Presentation.BranchCertificate.isReducedGroebnerBasis`) and that the
numerators specialize to Gröbner bases at all points of the condition
(`TauCeti.BasicCondition.Presentation.BranchCertificate.isGroebnerBasis_fiberIdeal`). -/
structure BranchCertificate {κ : Type*} [Fintype κ] (F : κ → MvPolynomial σ A) (J : Type w)
    [Fintype J] [LinearOrder J] where
  /-- The declared leading exponent of each basis element. -/
  exponent : J → σ →₀ ℕ
  /-- Representatives over `A[z]` of the basis elements on the chart. -/
  basis : J → MvPolynomial σ A[X]
  /-- A combination certifying that the coefficient at the declared leading exponent is `1`. -/
  leadingCombination : ∀ j, P.Combination ((basis j).coeff (exponent j) - 1)
  /-- Combinations certifying that the coefficients above the declared leading exponent vanish. -/
  aboveCombination :
    ∀ j, ∀ β ∈ (basis j).support, exponent j ≺[m] β → P.Combination ((basis j).coeff β)
  /-- Combinations certifying that the coefficients at the exponents other than the leading one
  that are divisible by the declared leading exponent of another basis element vanish. -/
  tailCombination : ∀ j, ∀ β ∈ (basis j).support, β ≠ exponent j → ∀ k, k ≠ j →
    exponent k ≤ β → P.Combination ((basis j).coeff β)
  /-- The declared leading exponents do not divide each other. -/
  not_exponent_le : ∀ j k, j ≠ k → ¬ exponent k ≤ exponent j
  /-- The coefficients expressing each basis element in terms of the generators. -/
  basisCoeff : J → κ → MvPolynomial σ A[X]
  /-- The certificate that each basis element is the stated combination of the generators. -/
  basisCertificate :
    ∀ j, P.PolynomialEqCertificate (basis j) (∑ i, basisCoeff j i * map Polynomial.C (F i))
  /-- The coefficients expressing each generator in terms of the basis. -/
  generatorCoeff : κ → J → MvPolynomial σ A[X]
  /-- The certificate that each generator is the stated combination of the basis elements. -/
  generatorCertificate :
    ∀ i, P.PolynomialEqCertificate (map Polynomial.C (F i)) (∑ j, generatorCoeff i j * basis j)
  /-- A reduction chain to zero of the S-polynomial of each pair of basis elements. -/
  sPolynomialChain : ∀ j k, j < k → P.ReductionChain m exponent basis
    (monomial (exponent k - exponent j) 1 * basis j -
      monomial (exponent j - exponent k) 1 * basis k)
  /-- The coefficients of the numerators in terms of the generators. -/
  numeratorCoeff : J → κ → MvPolynomial σ A
  /-- The power of the inequation by which each numerator differs from its basis element. -/
  numeratorExponent : J → ℕ
  /-- The certificate that each numerator maps to a power of the inequation times its basis
  element. -/
  numeratorCertificate : ∀ j, P.PolynomialEqCertificate
    (map Polynomial.C (∑ i, numeratorCoeff j i * F i))
    (C (Polynomial.C P.inequation ^ numeratorExponent j) * basis j)

namespace BranchCertificate

variable {κ : Type*} [Fintype κ] {F : κ → MvPolynomial σ A} {J : Type w} [Fintype J] [LinearOrder J]
  (w : P.BranchCertificate m F J)

/-! #### The basis on the chart -/

/-- On the chart, a certified basis element has coefficient `1` at its declared leading
exponent. -/
theorem coeff_map_basis_exponent (j : J) :
    (map P.toBasicCondition.presentationHom (w.basis j)).coeff (w.exponent j) = 1 := by
  rw [coeff_map, ← sub_eq_zero, ← map_one P.toBasicCondition.presentationHom, ← map_sub]
  exact (w.leadingCombination j).presentationHom_eq_zero

/-- On the chart, a certified basis element has vanishing coefficients above its declared leading
exponent. -/
theorem coeff_map_basis_eq_zero_of_lt {j : J} {β : σ →₀ ℕ} (hβ : w.exponent j ≺[m] β) :
    (map P.toBasicCondition.presentationHom (w.basis j)).coeff β = 0 :=
  coeff_map_presentationHom_eq_zero fun hβj ↦ w.aboveCombination j β hβj hβ

/-- On the chart, a certified basis element has vanishing coefficients at the exponents other than
its declared leading exponent that are divisible by the declared leading exponent of another basis
element. -/
theorem coeff_map_basis_eq_zero_of_exponent_le {j k : J} {β : σ →₀ ℕ} (hβ : β ≠ w.exponent j)
    (hkj : k ≠ j) (hk : w.exponent k ≤ β) :
    (map P.toBasicCondition.presentationHom (w.basis j)).coeff β = 0 :=
  coeff_map_presentationHom_eq_zero fun hβj ↦ w.tailCombination j β hβj hβ k hkj hk

/-- On a nonempty chart, the declared leading exponent of a certified basis element is its leading
exponent. -/
theorem degree_map_basis [Nontrivial P.toBasicCondition.coordinateRing] (j : J) :
    m.degree (map P.toBasicCondition.presentationHom (w.basis j)) = w.exponent j :=
  m.degree_eq_of_coeff_ne_zero (by rw [w.coeff_map_basis_exponent]; exact one_ne_zero)
    fun _ ↦ w.coeff_map_basis_eq_zero_of_lt

/-- On the chart, a certified basis element is monic. -/
theorem monic_map_basis (j : J) : m.Monic (map P.toBasicCondition.presentationHom (w.basis j)) := by
  rcases subsingleton_or_nontrivial P.toBasicCondition.coordinateRing with _ | _
  · exact MonomialOrder.Monic.of_subsingleton
  · rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, w.degree_map_basis,
      w.coeff_map_basis_exponent]

/-- On the chart, the S-polynomial of two certified basis elements has remainder `0` on division
by the certified basis. -/
theorem isRemainder_sPolynomial_zero {j k : J} (hjk : j < k) :
    m.IsRemainder (m.sPolynomial (map P.toBasicCondition.presentationHom (w.basis j))
        (map P.toBasicCondition.presentationHom (w.basis k)))
      (Set.range fun j ↦ map P.toBasicCondition.presentationHom (w.basis j)) 0 := by
  rcases subsingleton_or_nontrivial P.toBasicCondition.coordinateRing with _ | _
  · rw [Subsingleton.elim (m.sPolynomial _ _) 0, MonomialOrder.isRemainder_zero_left_iff]
  rw [← map_monomial_mul_sub_monomial_mul _ (w.monic_map_basis j) (w.monic_map_basis k)
    (w.degree_map_basis j) (w.degree_map_basis k)]
  exact (w.sPolynomialChain j k hjk).isRemainder_zero w.monic_map_basis w.degree_map_basis

/-- The certified basis generates the extension of the ideal to the coordinate ring. -/
theorem span_range_map_basis :
    Ideal.span (Set.range fun j ↦ map P.toBasicCondition.presentationHom (w.basis j)) =
      (Ideal.span (Set.range F)).map (map P.toBasicCondition.coefficientMap) := by
  rw [Ideal.map_span, ← Set.range_comp]
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun j ↦ ?_))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j ↦ ?_))
  · rw [(w.basisCertificate j).map_eq, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_mul, map_presentationHom_map_C]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Function.comp_apply, ← map_presentationHom_map_C,
      (w.generatorCertificate j).map_eq, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **Soundness of branch certificates on the chart.** On a nonempty chart, the certified basis is
a reduced monic Gröbner basis of the extension of the ideal to the coordinate ring. -/
theorem isReducedGroebnerBasis [Nontrivial P.toBasicCondition.coordinateRing] :
    m.IsReducedGroebnerBasis
      (Set.range fun j ↦ map P.toBasicCondition.presentationHom (w.basis j))
      ((Ideal.span (Set.range F)).map (map P.toBasicCondition.coefficientMap)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Buchberger's criterion, with the S-pairs `j < k` certified and the others by symmetry.
    rw [← w.span_range_map_basis, m.isGroebnerBasis_span_iff_isRemainder_sPolynomial_zero
      (by rintro _ ⟨j, rfl⟩ -; exact (w.monic_map_basis j).isUnit_leadingCoeff)]
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact w.isRemainder_sPolynomial_zero hjk
    · rw [MonomialOrder.sPolynomial_self, MonomialOrder.isRemainder_zero_left_iff]
    · have h := (MonomialOrder.isRemainder_zero_iff_hasTRepresentation.1
        (w.isRemainder_sPolynomial_zero hjk)).smul (-1)
      rw [neg_one_smul] at h
      rwa [MonomialOrder.isRemainder_zero_iff_hasTRepresentation,
        MonomialOrder.sPolynomial_antisymm, MonomialOrder.degree_neg]
  · rintro _ ⟨j, rfl⟩
    exact (w.monic_map_basis j).ne_zero
  · rintro _ ⟨j, rfl⟩
    exact w.monic_map_basis j
  · rintro _ ⟨j, rfl⟩ β hβ _ ⟨k, rfl⟩ hne hle
    have hkj : k ≠ j := fun h ↦ hne (h ▸ rfl)
    rw [w.degree_map_basis] at hle
    by_cases hβj : β = w.exponent j
    · exact w.not_exponent_le j k hkj.symm (hβj ▸ hle)
    · exact mem_support_iff.1 hβ (w.coeff_map_basis_eq_zero_of_exponent_le hβj hkj hle)

/-! #### Numerators -/

/-- The certified numerator `gⱼ = ∑ i, qⱼᵢ F i` of the `j`-th basis element. -/
noncomputable def numerator (j : J) : MvPolynomial σ A :=
  ∑ i, w.numeratorCoeff j i * F i

theorem numerator_def (j : J) : w.numerator j = ∑ i, w.numeratorCoeff j i * F i := (rfl)

/-- The certified numerators belong to the ideal generated by `F`. -/
theorem numerator_mem_span (j : J) : w.numerator j ∈ Ideal.span (Set.range F) :=
  sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- On the chart, the `j`-th numerator is `s^{nⱼ}` times the `j`-th basis element. -/
theorem map_coefficientMap_numerator (j : J) :
    map P.toBasicCondition.coefficientMap (w.numerator j) =
      C (P.toBasicCondition.coefficientMap (P.inequation ^ w.numeratorExponent j)) *
        map P.toBasicCondition.presentationHom (w.basis j) := by
  rw [← map_presentationHom_map_C, numerator, (w.numeratorCertificate j).map_eq, map_mul, map_C,
    map_pow, presentationHom_C, ← map_pow P.toBasicCondition.coefficientMap]

/-- **Soundness of branch certificates.** At every prime `p` of the presented condition, the
certified numerators specialize to a Gröbner basis of the fibre ideal at `p` of the ideal generated
by `F`. -/
theorem isGroebnerBasis_fiberIdeal {p : PrimeSpectrum A} (hp : p ∈ P.toBasicCondition.carrier) :
    m.IsGroebnerBasis (map (algebraMap A p.asIdeal.ResidueField) '' Set.range w.numerator)
      ((Ideal.span (Set.range F)).fiberIdeal p) := by
  have : Nontrivial P.toBasicCondition.coordinateRing := by
    rw [← not_subsingleton_iff_nontrivial, subsingleton_coordinateRing_iff]
    exact Set.ne_empty_iff_nonempty.2 ⟨p, hp⟩
  have hs (n : ℕ) : P.inequation ^ n ∉ p.asIdeal :=
    mt (p.isPrime.mem_of_pow_mem n) (P.mem_carrier_toBasicCondition.1 hp).2
  refine isGroebnerBasis_fiberIdeal_of_map_eq_C_mul w.isReducedGroebnerBasis.isGroebnerBasis
    w.isReducedGroebnerBasis.monic hp ?_ ?_ <;>
    rintro _ ⟨j, rfl⟩ <;>
    exact ⟨_, ⟨j, rfl⟩, _, hs _, w.map_coefficientMap_numerator j⟩

/-- **Soundness of branch certificates at field-valued points.** Along every ring map `ψ` to a
field that kills the generators of the equations of `P` and not its inequation, the certified
numerators specialize to a Gröbner basis of the specialized ideal. -/
theorem isGroebnerBasis_map {K : Type*} [Field K] (ψ : A →+* K)
    (hψ : ∀ i, ψ (P.equations i) = 0) (hs : ψ P.inequation ≠ 0) :
    m.IsGroebnerBasis (map ψ '' Set.range w.numerator) ((Ideal.span (Set.range F)).map (map ψ)) :=
  (m.isGroebnerBasis_map_iff_fiberIdeal _ ⟨_, RingHom.ker_isPrime ψ⟩ _ ψ rfl).2
    (w.isGroebnerBasis_fiberIdeal (P.mem_carrier_toBasicCondition.2
      ⟨fun i ↦ RingHom.mem_ker.2 (hψ i), fun h ↦ hs (RingHom.mem_ker.1 h)⟩))

/-- The branch of a comprehensive Gröbner system defined by a branch certificate: the presented
condition with the certified numerators. -/
noncomputable def toGroebnerSystemBranch [DecidableEq (MvPolynomial σ A)] :
    MonomialOrder.GroebnerSystemBranch m (Ideal.span (Set.range F)) where
  condition := P.toBasicCondition
  polynomials := Finset.univ.image w.numerator
  polynomials_subset := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_subset_iff]
    exact w.numerator_mem_span
  isGroebnerBasis_fiberIdeal p hp := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact w.isGroebnerBasis_fiberIdeal hp

@[simp]
theorem toGroebnerSystemBranch_condition [DecidableEq (MvPolynomial σ A)] :
    w.toGroebnerSystemBranch.condition = P.toBasicCondition := (rfl)

@[simp]
theorem coe_toGroebnerSystemBranch_polynomials [DecidableEq (MvPolynomial σ A)] :
    (w.toGroebnerSystemBranch.polynomials : Set (MvPolynomial σ A)) = Set.range w.numerator := by
  rw [toGroebnerSystemBranch, Finset.coe_image, Finset.coe_univ, Set.image_univ]

end BranchCertificate

/-! #### Existence of branch certificates -/

variable {κ : Type*} [Fintype κ] {F : κ → MvPolynomial σ A} {J : Type w} [Fintype J] [LinearOrder J]

omit [Fintype J] [LinearOrder J] in
/-- A polynomial over `A[z]` whose image on the chart lies in the ideal generated by the images of
finitely many polynomials `v i` has a certified expression as a combination of the `v i`. -/
private theorem exists_polynomialEqCertificate_sum {ν : Type*} [Fintype ν]
    {v : ν → MvPolynomial σ A[X]} {x : MvPolynomial σ A[X]}
    (hx : map P.toBasicCondition.presentationHom x ∈
      Ideal.span (Set.range fun i ↦ map P.toBasicCondition.presentationHom (v i))) :
    ∃ c : ν → MvPolynomial σ A[X], Nonempty (P.PolynomialEqCertificate x (∑ i, c i * v i)) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx
  choose c' hc' using fun i ↦
    map_surjective (σ := σ) _ P.toBasicCondition.presentationHom_surjective (c i)
  refine ⟨c', nonempty_polynomialEqCertificate_iff.2 ?_⟩
  simp only [map_sum, map_mul, hc', hc]

omit [LinearOrder J] in
/-- If a family over `A[z]` represents on the chart a Gröbner basis of the extension of the ideal
generated by `F`, then the family and the `F i` are certified combinations of each other. -/
private theorem exists_generation_certificates {basis : J → MvPolynomial σ A[X]}
    (hbasis : m.IsGroebnerBasis (Set.range fun j ↦ map P.toBasicCondition.presentationHom (basis j))
      ((Ideal.span (Set.range F)).map (map P.toBasicCondition.coefficientMap))) :
    (∃ a : J → κ → MvPolynomial σ A[X], ∀ j,
      Nonempty (P.PolynomialEqCertificate (basis j) (∑ i, a j i * map Polynomial.C (F i)))) ∧
    ∃ b : κ → J → MvPolynomial σ A[X], ∀ i,
      Nonempty (P.PolynomialEqCertificate (map Polynomial.C (F i)) (∑ j, b i j * basis j)) := by
  have hQ : (Ideal.span (Set.range F)).map (map P.toBasicCondition.coefficientMap) =
      Ideal.span (Set.range fun i ↦
        map P.toBasicCondition.presentationHom (map Polynomial.C (F i))) := by
    simp only [map_presentationHom_map_C]
    exact (Ideal.map_span _ _).trans (by rw [← Set.range_comp]; rfl)
  constructor
  · choose a ha using fun j ↦ exists_polynomialEqCertificate_sum (x := basis j)
      (by rw [← hQ]; exact hbasis.subset (Set.mem_range_self j))
    exact ⟨a, ha⟩
  · choose b hb using fun i ↦ exists_polynomialEqCertificate_sum (x := map Polynomial.C (F i))
      (by
        rw [← hbasis.ideal_eq_span, map_presentationHom_map_C]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i)))
    exact ⟨b, hb⟩

/-- **Existence of branch certificates.** Let the images on the chart of `P` of an injective family
`H` be a reduced monic Gröbner basis of the extension of the ideal generated by `F`, and let `gⱼ`
be elements of that ideal mapping to `s^{nⱼ} Hⱼ` on the chart. Then there is a branch certificate
whose basis represents `H` and whose numerators are the `gⱼ`. -/
theorem exists_branchCertificate
    {H : J → MvPolynomial σ P.toBasicCondition.coordinateRing}
    (hinj : Function.Injective H)
    (hH : m.IsReducedGroebnerBasis (Set.range H)
      ((Ideal.span (Set.range F)).map (map P.toBasicCondition.coefficientMap)))
    {g : J → MvPolynomial σ A} (hg : ∀ j, g j ∈ Ideal.span (Set.range F)) (n : J → ℕ)
    (hgH : ∀ j, map P.toBasicCondition.coefficientMap (g j) =
      C (P.toBasicCondition.coefficientMap (P.inequation ^ n j)) * H j) :
    ∃ w : P.BranchCertificate m F J,
      (∀ j, map P.toBasicCondition.presentationHom (w.basis j) = H j) ∧
        ∀ j, w.numerator j = g j := by
  -- Representatives over `A[z]` of the basis, and certified generation identities.
  choose basis hbasis using fun j ↦
    map_surjective (σ := σ) _ P.toBasicCondition.presentationHom_surjective (H j)
  set φ := P.toBasicCondition.presentationHom
  set Q := (Ideal.span (Set.range F)).map (map P.toBasicCondition.coefficientMap)
  have hrange : (Set.range fun j ↦ map φ (basis j)) = Set.range H := by simp only [hbasis]
  obtain ⟨⟨a, ha⟩, b, hb⟩ :=
    exists_generation_certificates (F := F) (by rw [hrange]; exact hH.isGroebnerBasis)
  choose q hq using fun j ↦ Ideal.mem_span_range_iff_exists_fun.1 (hg j)
  have hmonic (j : J) : m.Monic (map φ (basis j)) := hbasis j ▸ hH.monic _ ⟨j, rfl⟩
  have hcoeff (j : J) (β : σ →₀ ℕ) : φ ((basis j).coeff β) = (H j).coeff β := by
    rw [← coeff_map, hbasis]
  have hpoly {F₁ F₂ : MvPolynomial σ A[X]} (h : map φ F₁ = map φ F₂) :
      Nonempty (P.PolynomialEqCertificate F₁ F₂) := nonempty_polynomialEqCertificate_iff.2 h
  refine ⟨{
    exponent := fun j ↦ m.degree (H j)
    basis := basis
    leadingCombination := fun j ↦ (nonempty_combination_iff_presentationHom_eq_zero.2 (by
      rw [map_sub, hcoeff, map_one, ← MonomialOrder.leadingCoeff,
        (hH.monic _ ⟨j, rfl⟩).leadingCoeff_eq_one, sub_self])).some
    aboveCombination := fun j β _ hβ ↦ (nonempty_combination_iff_presentationHom_eq_zero.2 (by
      rw [hcoeff]; exact m.coeff_eq_zero_of_lt hβ)).some
    tailCombination := fun j β _ _ k hkj hk ↦
      (nonempty_combination_iff_presentationHom_eq_zero.2 (by
      rw [hcoeff]
      by_contra hne
      have hne' : H k ≠ H j := hinj.ne hkj
      exact hH.not_degree_le _ ⟨j, rfl⟩ β (mem_support_iff.2 hne) _ ⟨k, rfl⟩ hne' hk)).some
    not_exponent_le := fun j k hjk hle ↦ hjk (hinj (hH.eq_of_degree_le ⟨j, rfl⟩ ⟨k, rfl⟩ hle).symm)
    basisCoeff := a
    basisCertificate := fun j ↦ (ha j).some
    generatorCoeff := b
    generatorCertificate := fun i ↦ (hb i).some
    sPolynomialChain := fun j k _ ↦ (ReductionChain.nonempty (Q := Q)
      (by rw [hrange]; exact hH.isGroebnerBasis) hmonic
      (fun j ↦ by rw [hbasis]) (by
        rw [map_monomial_mul_sub_monomial_mul _ (hmonic j) (hmonic k) (by rw [hbasis])
          (by rw [hbasis]), hbasis, hbasis]
        exact MonomialOrder.sPolynomial_mem_ideal (hH.isGroebnerBasis.subset ⟨j, rfl⟩)
          (hH.isGroebnerBasis.subset ⟨k, rfl⟩))).some
    numeratorCoeff := q
    numeratorExponent := n
    numeratorCertificate := fun j ↦ (hpoly (by
      rw [map_presentationHom_map_C, hq, hgH, map_mul, map_C, hbasis]
      simp only [φ, map_pow, presentationHom_C])).some }, hbasis, fun j ↦ hq j⟩

/-- **Numerators of a reduced basis admit branch certificates.** If finitely many elements `G` of
the ideal generated by `F` are numerators of a reduced basis on the chart of `P`, then some of them
are the numerators of a branch certificate. -/
theorem _root_.TauCeti.BasicCondition.IsChartNumerators.exists_branchCertificate
    {G : Set (MvPolynomial σ A)}
    (hG : P.toBasicCondition.IsChartNumerators m (Ideal.span (Set.range F)) G)
    (hGI : G ⊆ Ideal.span (Set.range F)) (hfin : G.Finite) :
    ∃ (r : ℕ) (w : P.BranchCertificate m F (Fin r)), Set.range w.numerator ⊆ G := by
  obtain ⟨H, hH, hGH⟩ := isChartNumerators_iff.1 hG
  -- The reduced basis `H` is finite, since multiplication by the unit `s` maps it onto the image
  -- of `G`; enumerate it.
  have hHfin : H.Finite := Set.Finite.of_finite_image (by rw [← hGH]; exact hfin.image _)
    fun _ _ _ _ h ↦ (P.toBasicCondition.isUnit_coefficientMap_inequation.map C).mul_left_cancel h
  have := hHfin.to_subtype
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin H
  have hrange : Set.range (Subtype.val ∘ e.symm) = H := by
    rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ, Subtype.range_coe]
  choose g hgG hgH using fun j ↦
    (hGH ▸ Set.mem_image_of_mem _ (e.symm j).property :
      C (P.toBasicCondition.coefficientMap P.toBasicCondition.inequation) *
          (e.symm j : MvPolynomial σ P.toBasicCondition.coordinateRing) ∈
        map P.toBasicCondition.coefficientMap '' G)
  obtain ⟨w, -, hw⟩ := Presentation.exists_branchCertificate (F := F)
    (Subtype.val_injective.comp e.symm.injective) (by rw [hrange]; exact hH)
    (fun j ↦ hGI (hgG j)) (fun _ ↦ 1)
    (fun j ↦ by rw [pow_one, ← toBasicCondition_inequation]; exact hgH j)
  exact ⟨r, w, by rintro _ ⟨j, rfl⟩; rw [hw]; exact hgG j⟩

end Branch

/-! ### Certified systems -/

namespace BranchCertificate

variable {κ : Type*} [Fintype κ] {F : κ → MvPolynomial σ A} {L : Type*} {ι : L → Type*}
  [∀ l, Fintype (ι l)] {P : ∀ l, Presentation A (ι l)}
  {J : L → Type w} [∀ l, Fintype (J l)] [∀ l, LinearOrder (J l)]

/-- **Comprehensive Gröbner bases from certified branches.** If finitely many presented conditions
carry branch certificates and a coverage certificate, then the union of the certified numerators is
a comprehensive Gröbner basis of the ideal generated by `F`. -/
theorem isComprehensiveGroebnerBasis_iUnion [Fintype L] (w : ∀ l, (P l).BranchCertificate m F (J l))
    (hcov : CoverageCertificate P) :
    m.IsComprehensiveGroebnerBasis (⋃ l, Set.range (w l).numerator) (Ideal.span (Set.range F)) := by
  classical
  simpa using MonomialOrder.GroebnerSystemBranch.isComprehensiveGroebnerBasis_iUnion_polynomials
    (b := fun l ↦ (w l).toGroebnerSystemBranch) (by simpa using hcov.forall_exists_mem_carrier)

/-- **Field-valued points of a certified disjoint system.** Suppose finitely many presented
conditions carry branch certificates, a disjointness certificate and a coverage certificate. Then
along every ring map `ψ` to a field exactly one of the conditions is satisfied, and the certified
numerators of its branch specialize along `ψ` to a Gröbner basis of the specialized ideal. -/
theorem existsUnique_isGroebnerBasis_map [Fintype L]
    (w : ∀ l, (P l).BranchCertificate m F (J l)) (hdisj : DisjointnessCertificate P)
    (hcov : CoverageCertificate P) {K : Type*} [Field K] (ψ : A →+* K) :
    ∃! l, ((∀ i, ψ ((P l).equations i) = 0) ∧ ψ (P l).inequation ≠ 0) ∧
      m.IsGroebnerBasis (map ψ '' Set.range (w l).numerator)
        ((Ideal.span (Set.range F)).map (map ψ)) := by
  -- The conditions satisfied by `ψ` are those whose carrier contains the kernel of `ψ`.
  have hmem (l : L) : ((∀ i, ψ ((P l).equations i) = 0) ∧ ψ (P l).inequation ≠ 0) ↔
      (⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ : PrimeSpectrum A) ∈
        (P l).toBasicCondition.carrier := by
    rw [mem_carrier_toBasicCondition]
    simp only [RingHom.mem_ker]
  obtain ⟨l, hl⟩ := hcov.forall_exists_mem_carrier ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  have hψ := (hmem l).2 hl
  refine ⟨l, ⟨hψ, (w l).isGroebnerBasis_map ψ hψ.1 hψ.2⟩, fun l' ⟨hψ', _⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (hdisj.pairwise_disjoint hne) ((hmem l').1 hψ') hl

end BranchCertificate

/-- **Comprehensive Gröbner systems admit certificates.** Over a Noetherian ring, in finitely many
variables, the ideal generated by finitely many polynomials `F` has finitely many presented
conditions with a disjointness certificate, a coverage certificate and a branch certificate on each
condition. The conditions and branches are those of the disjoint comprehensive Gröbner system of
`MonomialOrder.GroebnerSystemBranch.exists_disjoint_system`. -/
theorem exists_branchCertificate_disjointnessCertificate_coverageCertificate [IsNoetherianRing A]
    [Finite σ] {κ : Type*} [Fintype κ] (m : MonomialOrder σ) (F : κ → MvPolynomial σ A) :
    ∃ (n : ℕ) (k r : Fin n → ℕ) (P : ∀ l, Presentation A (Fin (k l))),
      (∀ l, Nonempty ((P l).BranchCertificate m F (Fin (r l)))) ∧
        Nonempty (DisjointnessCertificate P) ∧ Nonempty (CoverageCertificate P) := by
  obtain ⟨n, b, hcov, hdisj, hb⟩ :=
    MonomialOrder.GroebnerSystemBranch.exists_disjoint_system m (Ideal.span (Set.range F))
  -- Present the equations of each condition by finitely many generators.
  choose k s hs using fun l ↦
    Submodule.fg_iff_exists_fin_generating_family.1
      (IsNoetherian.noetherian (b l).condition.equations)
  set P : ∀ l, Presentation A (Fin (k l)) := fun l ↦ ⟨s l, (b l).condition.inequation⟩
  have hP (l : Fin n) : (P l).toBasicCondition = (b l).condition := by
    have h : (P l).toBasicCondition.equations = (b l).condition.equations := by
      rw [toBasicCondition_equations]
      exact hs l
    exact congrArg₂ BasicCondition.mk h (toBasicCondition_inequation _)
  have hw (l : Fin n) : ∃ r, Nonempty ((P l).BranchCertificate m F (Fin r)) := by
    have h := (hb l).2
    rw [← hP l] at h
    obtain ⟨r, w, -⟩ := h.exists_branchCertificate (b l).polynomials_subset
      (b l).polynomials.finite_toSet
    exact ⟨r, ⟨w⟩⟩
  choose r hr using hw
  refine ⟨n, k, r, P, hr, nonempty_disjointnessCertificate_iff.2 ?_,
    nonempty_coverageCertificate_iff.2 ?_⟩
  · simpa only [hP] using hdisj
  · simpa only [hP] using hcov

end TauCeti.BasicCondition.Presentation
