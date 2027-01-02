/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.Data.Finsupp.PWO

/-!
# Reduced monic Gröbner bases

A reduced monic Gröbner basis contains no zero polynomial, all its elements are monic, and
no monomial of any basis element is divisible by the leading monomial of another element.
The restriction applies to the entire support, including the leading monomial.

## Main results

* `MonomialOrder.IsReducedGroebnerBasis.eq`: two reduced monic Gröbner bases of the same ideal
  are equal as sets. The proof first matches their minimal leading exponents, then uses
  cancellation of equal monic leading terms to identify the polynomials.
* `MonomialOrder.isReducedGroebnerBasis_image_minimal`: a criterion recognizing the reduced monic
  Gröbner basis from a prescribed lower set of standard monomials.
* `MonomialOrder.IsGroebnerBasis.exists_isReducedGroebnerBasis`: an ideal with a Gröbner basis
  whose nonzero members have unit leading coefficients has a reduced monic Gröbner basis. Its
  elements are `X^a - r`, for `a` minimal for divisibility among the leading exponents of `I`
  and `r` a remainder of `X^a`.
* `MonomialOrder.existsUnique_isReducedGroebnerBasis`: over a field, every ideal has exactly
  one reduced monic Gröbner basis.
* `MonomialOrder.IsReducedGroebnerBasis.eq_singleton_one_iff` and
  `MonomialOrder.isReducedGroebnerBasis_singleton_one_iff`: over a nontrivial ring, the reduced
  monic Gröbner basis `{1}` characterizes the unit ideal.
* `MonomialOrder.IsReducedGroebnerBasis.finite`: in finitely many variables a reduced monic
  Gröbner basis is finite, by Dickson's lemma.
* `MonomialOrder.IsReducedGroebnerBasis.mem_standardMonomials_of_mem_support` and
  `MonomialOrder.IsReducedGroebnerBasis.mem_standardMonomials_of_lt_degree`: the exponents of a
  basis element other than its leading exponent, and the proper divisors of its leading exponent,
  are standard monomials of the ideal.

Apart from finiteness, neither the variable type nor the bases need be finite. The coefficients
may be any commutative ring, including a ring with zero divisors; only the field corollaries
assume a field.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 2, §7,
  Theorem 5: existence and uniqueness of the reduced Gröbner basis.
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R] {m : MonomialOrder σ}
  {G H : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}

/-- A reduced monic Gröbner basis of `I`: a Gröbner basis consisting of nonzero monic
polynomials, with every monomial of each element irreducible by all the other elements.
The nonzero condition is explicit so that the definition also works over the zero ring. -/
structure IsReducedGroebnerBasis (m : MonomialOrder σ) (G : Set (MvPolynomial σ R))
    (I : Ideal (MvPolynomial σ R)) : Prop where
  /-- The set is a Gröbner basis of the ideal. -/
  isGroebnerBasis : m.IsGroebnerBasis G I
  /-- Zero is not a basis element. -/
  ne_zero : ∀ g ∈ G, g ≠ 0
  /-- Every basis element has leading coefficient one. -/
  monic : ∀ g ∈ G, m.Monic g
  /-- No term of a basis element is divisible by another basis element's leading monomial. -/
  not_degree_le : ∀ g ∈ G, ∀ c ∈ g.support, ∀ h ∈ G, h ≠ g → ¬ m.degree h ≤ c

/-- A commutative semiring over which a reduced monic Gröbner basis has an element is nontrivial. -/
theorem IsReducedGroebnerBasis.nontrivial (hG : m.IsReducedGroebnerBasis G I) {g} (hg : g ∈ G) :
    Nontrivial R := nontrivial_of_ne _ _ (m.leadingCoeff_ne_zero_iff.2 (hG.ne_zero g hg))

/-- In a reduced basis, divisibility between leading monomials forces the basis elements
to be equal. In particular the leading exponents are pairwise incomparable. -/
theorem IsReducedGroebnerBasis.eq_of_degree_le (hG : m.IsReducedGroebnerBasis G I)
    {g h : MvPolynomial σ R} (hg : g ∈ G) (hh : h ∈ G)
    (hle : m.degree h ≤ m.degree g) : h = g := by
  by_contra hne
  exact hG.not_degree_le g hg _ (m.degree_mem_support (hG.ne_zero g hg)) h hh hne hle

/-- Every leading exponent of a reduced basis occurs in any Gröbner basis of the same ideal.
This expresses minimality of its leading exponents, without assuming the other basis is
reduced or monic. -/
theorem IsReducedGroebnerBasis.exists_degree_eq (hG : m.IsReducedGroebnerBasis G I)
    (hH : m.IsGroebnerBasis H I) {g : MvPolynomial σ R} (hg : g ∈ G) :
    ∃ h ∈ H, h ≠ 0 ∧ m.degree h = m.degree g := by
  obtain ⟨h, hh, hh0, hhg⟩ := hH.exists_degree_le_degree
    (hG.isGroebnerBasis.subset hg) (hG.ne_zero g hg)
  obtain ⟨g', hg', _, hg'h⟩ := hG.isGroebnerBasis.exists_degree_le_degree (hH.subset hh) hh0
  have heq := hG.eq_of_degree_le hg hg' (hg'h.trans hhg)
  subst g'
  exact ⟨h, hh, hh0, le_antisymm hhg hg'h⟩

/-- Every exponent of an element `g` of a reduced basis of `I`, other than the leading exponent
of `g`, is a standard monomial of `I`. -/
theorem IsReducedGroebnerBasis.mem_standardMonomials_of_mem_support
    (hG : m.IsReducedGroebnerBasis G I) {g : MvPolynomial σ R} (hg : g ∈ G) {c : σ →₀ ℕ}
    (hc : c ∈ g.support) (hcg : c ≠ m.degree g) : c ∈ m.standardMonomials I := by
  refine hG.isGroebnerBasis.mem_standardMonomials_iff.2 fun h hh _ hhc ↦ ?_
  obtain rfl | hhg := eq_or_ne h g
  · exact hcg (m.toSyn.injective (le_antisymm (m.le_degree hc) (m.toSyn_monotone hhc)))
  · exact hG.not_degree_le g hg c hc h hh hhg hhc

/-- A proper divisor of the leading exponent of an element of a reduced basis of `I` is a standard
monomial of `I`. -/
theorem IsReducedGroebnerBasis.mem_standardMonomials_of_lt_degree
    (hG : m.IsReducedGroebnerBasis G I) {g : MvPolynomial σ R} (hg : g ∈ G) {c : σ →₀ ℕ}
    (hc : c < m.degree g) : c ∈ m.standardMonomials I := by
  refine hG.isGroebnerBasis.mem_standardMonomials_iff.2 fun h hh _ hhc ↦ ?_
  obtain rfl := hG.eq_of_degree_le hg hh (hhc.trans hc.le)
  exact hc.not_ge hhc

/-- The empty set is a reduced monic Gröbner basis of the zero ideal. -/
@[simp]
theorem isReducedGroebnerBasis_empty (m : MonomialOrder σ) :
    m.IsReducedGroebnerBasis (∅ : Set (MvPolynomial σ R)) ⊥ := by
  refine ⟨IsGroebnerBasis.mk (Set.empty_subset _) ?_, by simp, by simp, by simp⟩
  simp

/-- A reduced monic Gröbner basis is empty exactly when its ideal is zero. -/
theorem IsReducedGroebnerBasis.eq_empty_iff (hG : m.IsReducedGroebnerBasis G I) :
    G = ∅ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro p hp
    by_contra hp0
    obtain ⟨g, hg, _⟩ := hG.isGroebnerBasis.exists_degree_le_degree hp hp0
    simp [h] at hg
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro g hg
    apply hG.ne_zero g hg
    simpa [h] using hG.isGroebnerBasis.subset hg

/-- Over a nontrivial ring, `{1}` is a reduced monic Gröbner basis of the unit ideal. -/
theorem isReducedGroebnerBasis_singleton_one [Nontrivial R] (m : MonomialOrder σ) :
    m.IsReducedGroebnerBasis ({1} : Set (MvPolynomial σ R)) ⊤ := by
  refine ⟨(isGroebnerBasis_iff_forall_exists_degree_le_degree ?_).2
    ⟨by simp, fun _ _ _ ↦ ⟨1, rfl, one_ne_zero, by simp⟩⟩, by simp, by simp [monic_one], by simp⟩
  simp

/-- Over a nontrivial ring, `{1}` is a reduced monic Gröbner basis of `I` exactly when `I` is the
unit ideal. -/
@[simp]
theorem isReducedGroebnerBasis_singleton_one_iff [Nontrivial R] (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ R)} : m.IsReducedGroebnerBasis {1} I ↔ I = ⊤ :=
  ⟨fun h ↦ (Ideal.eq_top_iff_one I).mpr (h.isGroebnerBasis.subset rfl),
    fun h ↦ h ▸ isReducedGroebnerBasis_singleton_one m⟩

/-- The leading exponents of a reduced basis form an antichain for divisibility. -/
theorem IsReducedGroebnerBasis.isAntichain_image_degree (hG : m.IsReducedGroebnerBasis G I) :
    IsAntichain (· ≤ ·) (m.degree '' G) := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ hne hle
  exact hne (congrArg m.degree (hG.eq_of_degree_le hh hg hle))

/-- The leading exponents of a reduced basis are exactly the minimal nonstandard monomials. -/
theorem IsReducedGroebnerBasis.image_degree_eq_minimal (hG : m.IsReducedGroebnerBasis G I) :
    m.degree '' G = {e | Minimal (· ∉ m.standardMonomials I) e} := by
  have he := hG.isGroebnerBasis.upperClosure_image_degree hG.ne_zero
  ext e
  rw [← hG.isAntichain_image_degree.minimal_mem_upperClosure_iff_mem]
  simp only [Set.mem_ofPred_eq, ← Set.mem_compl_iff (s := m.standardMonomials I), ← he,
    SetLike.mem_coe]

/-- **Finiteness of reduced Gröbner bases.** In finitely many variables a reduced monic
Gröbner basis is finite. -/
theorem IsReducedGroebnerBasis.finite [Finite σ] (hG : m.IsReducedGroebnerBasis G I) :
    G.Finite := by
  have hinj : Set.InjOn m.degree G := fun _ hg _ hh hgh ↦ hG.eq_of_degree_le hh hg hgh.le
  refine Set.Finite.of_finite_image ?_ hinj
  exact WellQuasiOrderedLE.finite_of_isAntichain hG.isAntichain_image_degree

end CommSemiring

section CommRing

variable [CommRing R] {m : MonomialOrder σ}
  {G H : Set (MvPolynomial σ R)} {I J : Ideal (MvPolynomial σ R)}

/-- Elements of two reduced monic Gröbner bases of the same ideal with the same leading
exponent are equal. -/
theorem IsReducedGroebnerBasis.eq_of_degree_eq (hG : m.IsReducedGroebnerBasis G I)
    (hH : m.IsReducedGroebnerBasis H I) {g h : MvPolynomial σ R} (hg : g ∈ G) (hh : h ∈ H)
    (hdeg : m.degree g = m.degree h) : g = h := by
  classical
  by_contra hne
  have hdiff : g - h ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨b, hb, _, hbd⟩ := hG.isGroebnerBasis.exists_degree_le_degree
    (I.sub_mem (hG.isGroebnerBasis.subset hg) (hH.isGroebnerBasis.subset hh)) hdiff
  have htop : m.degree g ≤ m.degree (g - h) := by
    rcases Finset.mem_union.mp (support_sub σ g h (m.degree_mem_support hdiff)) with hc | hc
    · have hbg : b = g := by
        by_contra hbg
        exact hG.not_degree_le g hg _ hc b hb hbg hbd
      simpa [hbg] using hbd
    · obtain ⟨b', hb', _, hb'd⟩ := hG.exists_degree_eq hH.isGroebnerBasis hb
      have hb'h : b' = h := by
        by_contra hb'h
        exact hH.not_degree_le h hh _ hc b' hb' hb'h (hb'd ▸ hbd)
      rwa [← hb'd, hb'h, ← hdeg] at hbd
  have heq : m.degree (g - h) = m.degree g := m.toSyn.injective <|
    le_antisymm (by simpa [hdeg] using (m.degree_sub_le (f := g) (g := h)))
      (m.toSyn_monotone htop)
  have hz : (g - h).coeff (m.degree g) = 0 := by
    rw [AddMonoidAlgebra.coeff_sub_apply, (hG.monic g hg).coeff_degree, hdeg,
      (hH.monic h hh).coeff_degree, sub_self]
  exact (mem_support_iff.mp (heq ▸ m.degree_mem_support hdiff)) hz

/-- **Uniqueness of the reduced monic Gröbner basis.** Any two reduced monic Gröbner bases
of the same ideal are equal, over an arbitrary commutative coefficient ring. -/
theorem IsReducedGroebnerBasis.eq (hG : m.IsReducedGroebnerBasis G I)
    (hH : m.IsReducedGroebnerBasis H I) : G = H := by
  apply Set.Subset.antisymm
  · intro g hg
    obtain ⟨h, hh, _, hdeg⟩ := hG.exists_degree_eq hH.isGroebnerBasis hg
    exact (hG.eq_of_degree_eq hH hg hh hdeg.symm) ▸ hh
  · intro h hh
    obtain ⟨g, hg, _, hdeg⟩ := hH.exists_degree_eq hG.isGroebnerBasis hh
    exact (hH.eq_of_degree_eq hG hh hg hdeg.symm) ▸ hg

/-- Reduced monic Gröbner bases agree exactly when the ideals they describe agree. -/
theorem IsReducedGroebnerBasis.eq_iff_ideal_eq (hG : m.IsReducedGroebnerBasis G I)
    (hH : m.IsReducedGroebnerBasis H J) : G = H ↔ I = J := by
  refine ⟨fun h ↦ ?_, fun h ↦ hG.eq (h ▸ hH)⟩
  rw [hG.isGroebnerBasis.ideal_eq_span, hH.isGroebnerBasis.ideal_eq_span, h]

/-- Over a nontrivial ring, a reduced monic Gröbner basis is `{1}` exactly when its ideal is the
unit ideal. -/
theorem IsReducedGroebnerBasis.eq_singleton_one_iff [Nontrivial R]
    (hG : m.IsReducedGroebnerBasis G I) : G = {1} ↔ I = ⊤ :=
  hG.eq_iff_ideal_eq (isReducedGroebnerBasis_singleton_one m)

/-- **A criterion for reduced Gröbner bases.** Let `E` be a lower set of exponents such that no
nonzero element of `J` is supported on `E`. If, for every minimal element `e` of the complement of
`E`, the ideal `J` contains a polynomial `g e = X^e + (terms in E that are smaller than e)`, then
these polynomials form the reduced monic Gröbner basis of `J`. -/
theorem isReducedGroebnerBasis_image_minimal [Nontrivial R] {J : Ideal (MvPolynomial σ R)}
    {E : Set (σ →₀ ℕ)} (hE : IsLowerSet E) {g : (σ →₀ ℕ) → MvPolynomial σ R}
    (hgJ : ∀ e, Minimal (· ∉ E) e → g e ∈ J)
    (hcoeff : ∀ e, Minimal (· ∉ E) e → (g e).coeff e = 1)
    (htail : ∀ e, Minimal (· ∉ E) e → ∀ c ∈ (g e).support, c ≠ e →
      c ∈ E ∧ m.toSyn c ≤ m.toSyn e)
    (hJ : ∀ r ∈ J, r ∈ restrictSupport R E → r = 0) :
    m.IsReducedGroebnerBasis (g '' {e | Minimal (· ∉ E) e}) J := by
  have hdeg (e) (he : Minimal (· ∉ E) e) : m.degree (g e) = e := by
    refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree ?_))
    · obtain rfl | hce := eq_or_ne c e
      exacts [le_rfl, (htail e he c hc hce).2]
    · rw [mem_support_iff, hcoeff e he]
      exact one_ne_zero
  have hmonic (e) (he : Minimal (· ∉ E) e) : m.Monic (g e) := by
    rw [Monic, leadingCoeff, hdeg e he, hcoeff e he]
  have hunit : ∀ p ∈ g '' {e | Minimal (· ∉ E) e}, p ≠ 0 → IsUnit (m.leadingCoeff p) := by
    rintro _ ⟨e, he, rfl⟩ -
    exact (hmonic e he).isUnit_leadingCoeff
  have hsub : g '' {e | Minimal (· ∉ E) e} ⊆ J := Set.image_subset_iff.2 hgJ
  refine ⟨isGroebnerBasis_iff_isRemainder_zero.2 ⟨hsub, fun f hf ↦ ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := exists_isRemainder hunit f
    have hrJ : r ∈ J := by
      simpa using J.sub_mem hf (Ideal.span_le.2 hsub hr.sub_mem_span)
    suffices r = 0 from this ▸ hr
    refine hJ r hrJ ((mem_restrictSupport_iff R).2 fun c hc ↦ by_contra fun hcE ↦ ?_)
    obtain ⟨e, hec, he⟩ := exists_minimal_le_of_wellFoundedLT (· ∉ E) c hcE
    exact hr.not_degree_le hc ⟨e, he, rfl⟩ (hmonic e he).ne_zero ((hdeg e he).le.trans hec)
  · rintro _ ⟨e, he, rfl⟩
    exact (hmonic e he).ne_zero
  · rintro _ ⟨e, he, rfl⟩
    exact hmonic e he
  · rintro _ ⟨e, he, rfl⟩ c hc _ ⟨e', he', rfl⟩ hne hle
    replace he : Minimal (· ∉ E) e := he
    replace he' : Minimal (· ∉ E) e' := he'
    rw [hdeg e' he'] at hle
    obtain rfl | hce := eq_or_ne c e
    · exact hne (congrArg g (he.eq_of_le he'.prop hle))
    · exact he'.prop (hE hle (htail e he c hc hce).1)

/-- **Existence of the reduced monic Gröbner basis.** An ideal with a Gröbner basis whose
nonzero members have unit leading coefficients has a reduced monic Gröbner basis.

For each exponent `a` minimal, for divisibility, among the leading exponents of nonzero elements
of `I`, the basis element is `X^a - r`, where `r` is a remainder of `X^a` on division by `G`. -/
theorem IsGroebnerBasis.exists_isReducedGroebnerBasis (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    ∃ H, m.IsReducedGroebnerBasis H I := by
  cases subsingleton_or_nontrivial R
  · exact ⟨∅, Subsingleton.elim ⊥ I ▸ isReducedGroebnerBasis_empty m⟩
  classical
  choose r hr using fun a : σ →₀ ℕ ↦ exists_isRemainder hG (monomial a (1 : R))
  have hred {a : σ →₀ ℕ} (ha : a ∉ m.standardMonomials I) :
      monomial a 1 - r a ∈ I ∧ monomial a 1 - r a ≠ 0 ∧ m.degree (monomial a 1 - r a) = a ∧
        m.Monic (monomial a 1 - r a) := by
    rw [← Set.mem_compl_iff, ← image_degree_eq_compl_standardMonomials] at ha
    obtain ⟨p, ⟨hp, hp0⟩, hpa⟩ := ha
    exact h.monic_monomial_sub_of_isRemainder (hr a) hp hp0 hpa
  refine ⟨_, isReducedGroebnerBasis_image_minimal (E := m.standardMonomials I)
    (g := fun a ↦ monomial a 1 - r a) (m.isLowerSet_standardMonomials I)
    (fun a ha ↦ (hred ha.prop).1) (fun a ha ↦ ?_) (fun a ha c hc hca ↦ ⟨?_, ?_⟩)
    fun f hf hfE ↦ ?_⟩
  · obtain ⟨-, -, hdeg, hmonic⟩ := hred ha.prop
    simpa only [hdeg] using hmonic.coeff_degree
  · refine (mem_restrictSupport_iff R).1 (h.mem_restrictSupport_of_isRemainder (hr a)) ?_
    refine (Finset.mem_union.1 (support_sub σ _ _ hc)).resolve_left fun hc ↦ hca ?_
    exact Finset.mem_singleton.1 (support_monomial_subset hc)
  · exact (m.le_degree hc).trans_eq (congrArg m.toSyn (hred ha.prop).2.2.1)
  · exact Submodule.disjoint_def.1 (disjoint_restrictSupport_standardMonomials m I) f hfE hf

end CommRing

section Field

variable {k : Type*} [Field k]

/-- Over a field, every ideal has a reduced monic Gröbner basis. -/
theorem exists_isReducedGroebnerBasis (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    ∃ G, m.IsReducedGroebnerBasis G I :=
  (isGroebnerBasis_self I).exists_isReducedGroebnerBasis fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg

/-- Over a field, every ideal has exactly one reduced monic Gröbner basis. -/
theorem existsUnique_isReducedGroebnerBasis (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ k)) : ∃! G, m.IsReducedGroebnerBasis G I :=
  let ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis I
  ⟨G, hG, fun _ hH ↦ hH.eq hG⟩

end Field

end MonomialOrder
