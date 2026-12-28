/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.MonomialOrder.InsertNth
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
public import TauCeti.RingTheory.MvPolynomial.Homogenization
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.CoefficientMap

/-!
# Dehomogenizing Gröbner bases of homogeneous ideals

Let `m` be a monomial order on the exponents in `n` variables, and let `i : Fin (n + 1)`. Order the
exponents in `n + 1` variables by `MonomialOrder.insertNth m i`: first by `m` on the coordinates
other than `i`, then by the exponent of `Xᵢ`. Setting `Xᵢ = 1` (`TauCeti.dehomogenize i`) maps
distinct monomials of a homogeneous polynomial to distinct monomials, in an order-preserving way.
So the leading monomial of the dehomogenization of a homogeneous polynomial `p` is the leading
monomial of `p` with its `i`-th exponent dropped, and the leading coefficient does not change.

Consequently, if `G` is a Gröbner basis of a homogeneous ideal `I`, then the dehomogenizations of
the members of `G` form a Gröbner basis of the dehomogenization of `I`, over any commutative ring.
Every element of the dehomogenized ideal is the dehomogenization of a homogeneous element of `I`,
whose leading term is a combination of the leading terms of `G`. If the members of `G` are
homogeneous, dehomogenizing this combination expresses the leading term of the element. In general
the leading coefficient of a member `g` of `G` may change, but only by the leading coefficients of
homogeneous components of `g`, which are elements of `I` with smaller leading monomials, so the
result follows by induction. The order `m` need not be graded.

Applied to the homogenization `Jʰ` of an ideal `J` (`Ideal.homogenization`), after changing the
coefficients along `φ : A →+* R`, this dehomogenizes a Gröbner basis of the extension of `Jʰ` to a
Gröbner basis of the extension of `J`, with leading coefficients one if the basis is reduced. Over
a chart of a parameter space on which the homogenized ideal has a reduced Gröbner basis, this
produces a monic Gröbner basis of the original ideal.

## Main statements

* `MonomialOrder.degree_dehomogenize_of_isHomogeneous`,
  `MonomialOrder.leadingCoeff_dehomogenize_of_isHomogeneous`: dehomogenizing a homogeneous
  polynomial drops the `i`-th entry of its leading exponent and keeps its leading coefficient.
* `MonomialOrder.IsGroebnerBasis.image_dehomogenize`: a Gröbner basis of a homogeneous ideal
  dehomogenizes to a Gröbner basis of the dehomogenized ideal.
* `MonomialOrder.IsGroebnerBasis.image_dehomogenize_of_homogenization`: a Gröbner basis of the
  extension of `Jʰ` along `φ` dehomogenizes to a Gröbner basis of the extension of `J` along `φ`.
* `MonomialOrder.IsReducedGroebnerBasis.monic_dehomogenize`: the members of the reduced Gröbner
  basis of a homogeneous ideal dehomogenize to polynomials with leading coefficient one.

## References

* David Cox, John Little and Donal O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer,
  2015, Section 8.4, Theorem 4 and its proof, for graded orders over a field.
* Antonio Montes and Michael Wibmer, *Gröbner bases for polynomial systems with parameters*,
  J. Symbolic Comput. 45 (2010), 1391-1425, Lemma 9 and Proposition 10.
-/

public section

open MvPolynomial TauCeti
open scoped MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MonomialOrder

variable {R : Type*} {n : ℕ} {m : MonomialOrder (Fin n)} {i : Fin (n + 1)}

section CommSemiring

variable [CommSemiring R] {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ}

/-- For the order `m.insertNth i`, the leading exponent of the dehomogenization of a polynomial is
at most its leading exponent with the `i`-th entry dropped. -/
theorem degree_dehomogenize_le (p : MvPolynomial (Fin (n + 1)) R) :
    m.degree (dehomogenize i p) ≼[m]
      Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove) := by
  refine m.degree_le_iff.2 fun c hc ↦ ?_
  obtain ⟨s, hs, rfl⟩ := exists_mem_support_of_mem_support_dehomogenize i hc
  exact m.le_of_insertNth_le i ((m.insertNth i).le_degree hs)

/-- If the dehomogenization of `p` has a nonzero coefficient at the leading exponent of `p` with the
`i`-th entry dropped, then that is its leading exponent. -/
private theorem degree_dehomogenize_of_coeff_ne_zero
    (hp : (dehomogenize i p).coeff
      (Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove)) ≠ 0) :
    m.degree (dehomogenize i p) =
      Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove) :=
  m.toSyn.injective <|
    (degree_dehomogenize_le p).antisymm (m.le_degree (mem_support_iff.2 hp))

/-- **Leading exponent of a dehomogenization.** For the order `m.insertNth i`, the leading exponent
of the dehomogenization of a homogeneous polynomial is its leading exponent with the `i`-th entry
dropped. -/
theorem degree_dehomogenize_of_isHomogeneous (hp : p.IsHomogeneous d) :
    m.degree (dehomogenize i p) =
      Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · ext
    simp
  set D := (m.insertNth i).degree p
  have hD : D ∈ p.support := (m.insertNth i).degree_mem_support hp0
  -- The coefficient at the restriction of `D` is the leading coefficient of `p`.
  have hcoeff :
      (dehomogenize i p).coeff (Finsupp.equivFunOnFinite.symm (D ∘ i.succAbove)) = p.coeff D :=
    coeff_dehomogenize_of_isHomogeneous hp i <| by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hD)
  exact degree_dehomogenize_of_coeff_ne_zero (by rwa [hcoeff, ← mem_support_iff])

/-- **Leading coefficient of a dehomogenization.** For the order `m.insertNth i`, dehomogenizing a
homogeneous polynomial preserves its leading coefficient. -/
theorem leadingCoeff_dehomogenize_of_isHomogeneous (hp : p.IsHomogeneous d) :
    m.leadingCoeff (dehomogenize i p) = (m.insertNth i).leadingCoeff p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rw [leadingCoeff, degree_dehomogenize_of_isHomogeneous hp, leadingCoeff]
  refine coeff_dehomogenize_of_isHomogeneous hp i ?_
  rw [Finsupp.degree_eq_weight_one]
  exact hp (mem_support_iff.mp ((m.insertNth i).degree_mem_support hp0))

/-- For the order `m.insertNth i`, the leading term of the dehomogenization of a homogeneous
polynomial is the dehomogenization of its leading term. -/
theorem leadingTerm_dehomogenize_of_isHomogeneous (hp : p.IsHomogeneous d) :
    m.leadingTerm (dehomogenize i p) = dehomogenize i ((m.insertNth i).leadingTerm p) := by
  rw [leadingTerm, leadingTerm, dehomogenize_monomial, degree_dehomogenize_of_isHomogeneous hp,
    leadingCoeff_dehomogenize_of_isHomogeneous hp]

/-- Dehomogenizing a homogeneous polynomial with leading coefficient one for `m.insertNth i` gives a
polynomial with leading coefficient one for `m`. -/
theorem Monic.dehomogenize_of_isHomogeneous (hp : p.IsHomogeneous d)
    (hm : (m.insertNth i).Monic p) : m.Monic (dehomogenize i p) := by
  rw [Monic, leadingCoeff_dehomogenize_of_isHomogeneous hp]
  exact hm

/-- The coefficient of the dehomogenization of `p` at the leading exponent of `p` with the `i`-th
entry dropped is the leading coefficient of `p` plus the contributions of the homogeneous components
of `p` not containing its leading term. -/
private theorem coeff_dehomogenize_eq_leadingCoeff_add_sum (p : MvPolynomial (Fin (n + 1)) R) :
    (dehomogenize i p).coeff
        (Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove)) =
      (m.insertNth i).leadingCoeff p +
        ∑ e ∈ (Finset.range (p.totalDegree + 1)).erase ((m.insertNth i).degree p).degree,
          (dehomogenize i (homogeneousComponent e p)).coeff
            (Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove)) := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  set D := (m.insertNth i).degree p
  have hlead : (dehomogenize i (homogeneousComponent D.degree p)).coeff
      (Finsupp.equivFunOnFinite.symm (D ∘ i.succAbove)) = (m.insertNth i).leadingCoeff p := by
    rw [coeff_dehomogenize_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _) i rfl,
      coeff_homogeneousComponent, ite_eq_left rfl, leadingCoeff]
  have hmem : D.degree ∈ Finset.range (p.totalDegree + 1) :=
    Finset.mem_range_succ_iff.2 (le_totalDegree ((m.insertNth i).degree_mem_support hp0))
  rw [← hlead, Finset.add_sum_erase _ (fun e ↦ (dehomogenize i (homogeneousComponent e p)).coeff
    (Finsupp.equivFunOnFinite.symm (D ∘ i.succAbove))) hmem, ← coeff_sum, ← map_sum,
    sum_homogeneousComponent]

/-- If a homogeneous component `q` of `p` not containing the leading term of `p` contributes to the
coefficient in `coeff_dehomogenize_eq_leadingCoeff_add_sum`, then the leading exponent of `q` is
smaller than that of `p`, both agree away from the `i`-th entry, and the contribution is the leading
coefficient of `q`. -/
private theorem degree_homogeneousComponent_lt_of_coeff_dehomogenize_ne_zero {e : ℕ}
    (he : e ≠ ((m.insertNth i).degree p).degree)
    (h0 : (dehomogenize i (homogeneousComponent e p)).coeff
      (Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove)) ≠ 0) :
    (m.insertNth i).degree (homogeneousComponent e p) ≺[m.insertNth i] (m.insertNth i).degree p ∧
      Finsupp.equivFunOnFinite.symm
          ((m.insertNth i).degree (homogeneousComponent e p) ∘ i.succAbove) =
        Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove) ∧
      (dehomogenize i (homogeneousComponent e p)).coeff
          (Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove)) =
        (m.insertNth i).leadingCoeff (homogeneousComponent e p) := by
  classical
  set q := homogeneousComponent e p
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at h0
  have hqd := (m.insertNth i).degree_mem_support hq0
  rw [mem_support_iff, coeff_homogeneousComponent, ne_eq, ite_eq_right_iff, not_forall] at hqd
  obtain ⟨hqe, hqp⟩ := hqd
  have hle : (m.insertNth i).degree q ≼[m.insertNth i] (m.insertNth i).degree p :=
    (m.insertNth i).le_degree (mem_support_iff.2 hqp)
  have hres : Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree q ∘ i.succAbove) =
      Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree p ∘ i.succAbove) :=
    m.toSyn.injective <| (m.le_of_insertNth_le i hle).antisymm <|
      (m.le_degree (mem_support_iff.2 h0)).trans (degree_dehomogenize_le q)
  refine ⟨hle.lt_of_ne fun h ↦ he ?_, hres, ?_⟩
  · rw [← (m.insertNth i).toSyn.injective h, hqe]
  · rw [← hres, coeff_dehomogenize_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _) i hqe,
      leadingCoeff]

end CommSemiring

variable [CommRing R] {I : Ideal (MvPolynomial (Fin (n + 1)) R)}
  {G : Set (MvPolynomial (Fin (n + 1)) R)}

/-- Let `G` be a Gröbner basis for `m.insertNth i` of a homogeneous ideal `I`. The leading
coefficient of `f ∈ I` is a combination of the leading coefficients of those dehomogenizations of
members of `G` whose leading exponents divide the leading exponent of `f` with the `i`-th entry
dropped. -/
private theorem IsGroebnerBasis.leadingCoeff_mem_span_leadingCoeff_dehomogenize
    (hI : I.IsHomogeneous (homogeneousSubmodule _ R)) (hG : (m.insertNth i).IsGroebnerBasis G I)
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f ∈ I) :
    (m.insertNth i).leadingCoeff f ∈
      Ideal.span (m.leadingCoeff '' {h ∈ dehomogenize i '' G |
        m.degree h ≤ Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree f ∘ i.succAbove)}) := by
  classical
  induction hD : (m.insertNth i).toSyn ((m.insertNth i).degree f) using
    WellFoundedLT.induction generalizing f with
  | ind D ih =>
  subst hD
  -- It suffices to treat the leading coefficients of the `g ∈ G` whose leading exponent divides
  -- that of `f`.
  have hlt : (m.insertNth i).leadingTerm f ∈ Ideal.span ((m.insertNth i).leadingTerm '' G) :=
    hG.span_leadingTerm_image ▸ Ideal.subset_span ⟨f, hf, rfl⟩
  have hlc := coeff_mem_span_leadingCoeff hlt ((m.insertNth i).degree f)
  rw [leadingTerm, coeff_monomial, ite_eq_left rfl] at hlc
  refine Ideal.span_le.2 ?_ hlc
  rintro _ ⟨g, ⟨hg, hgf⟩, rfl⟩
  have hEf : Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree g ∘ i.succAbove) ≤
      Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree f ∘ i.succAbove) :=
    fun j ↦ hgf (i.succAbove j)
  -- Such a leading coefficient is a coefficient of the dehomogenization of `g`, minus the
  -- contributions of the other homogeneous components of `g`.
  rw [SetLike.mem_coe, ← sub_eq_of_eq_add (coeff_dehomogenize_eq_leadingCoeff_add_sum g)]
  refine sub_mem ?_ (sum_mem fun e he ↦ ?_)
  · by_cases h0 : (dehomogenize i g).coeff
        (Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree g ∘ i.succAbove)) = 0
    · exact h0 ▸ zero_mem _
    have hdeg := degree_dehomogenize_of_coeff_ne_zero h0
    exact Ideal.subset_span ⟨_, ⟨⟨g, hg, rfl⟩, hdeg.trans_le hEf⟩, by rw [leadingCoeff, hdeg]⟩
  · by_cases h0 : (dehomogenize i (homogeneousComponent e g)).coeff
        (Finsupp.equivFunOnFinite.symm ((m.insertNth i).degree g ∘ i.succAbove)) = 0
    · exact h0 ▸ zero_mem _
    -- The induction hypothesis applies to a component which contributes.
    obtain ⟨hlt, hres, hcoeff⟩ :=
      degree_homogeneousComponent_lt_of_coeff_dehomogenize_ne_zero (Finset.mem_erase.1 he).1 h0
    have hmem := ih _ (hlt.trans_le ((m.insertNth i).toSyn_monotone hgf))
      (homogeneousComponent_mem_of_mem hI (hG.subset hg) e) rfl
    rw [hres] at hmem
    rw [hcoeff]
    refine Ideal.span_mono (Set.image_mono ?_) hmem
    exact fun _ hh ↦ ⟨hh.1, hh.2.trans hEf⟩

/-- **Dehomogenizing a Gröbner basis of a homogeneous ideal.** If `G` is a Gröbner basis of a
homogeneous ideal `I` for the order `m.insertNth i`, then the dehomogenizations of the members of
`G` form a Gröbner basis for `m` of the dehomogenization of `I`. The members of `G` need not be
homogeneous. -/
theorem IsGroebnerBasis.image_dehomogenize (hI : I.IsHomogeneous (homogeneousSubmodule _ R))
    (hG : (m.insertNth i).IsGroebnerBasis G I) :
    m.IsGroebnerBasis (dehomogenize i '' G)
      (I.map (RingHomClass.toRingHom (dehomogenize (R := R) i))) := by
  have hsub : dehomogenize i '' G ⊆ I.map (RingHomClass.toRingHom (dehomogenize (R := R) i)) := by
    rintro _ ⟨g, hg, rfl⟩
    exact Ideal.mem_map_of_mem (RingHomClass.toRingHom (dehomogenize (R := R) i)) (hG.subset hg)
  refine .mk hsub (le_antisymm ?_ (Ideal.span_mono (Set.image_mono hsub)))
  rw [Ideal.span_le]
  rintro _ ⟨f, hf, rfl⟩
  -- Lift `f` to a homogeneous element `q` of `I`, which has the same leading coefficient.
  obtain ⟨q, hqI, ⟨e, hq⟩, rfl⟩ := hI.exists_mem_isHomogeneous_dehomogenize_eq hf
  rw [SetLike.mem_coe, leadingTerm, degree_dehomogenize_of_isHomogeneous hq,
    leadingCoeff_dehomogenize_of_isHomogeneous hq]
  exact monomial_mem_span_leadingTerm_of_mem_span_leadingCoeff
    (hG.leadingCoeff_mem_span_leadingCoeff_dehomogenize hI hqI)

/-- The members of a reduced Gröbner basis of a homogeneous ideal for the order `m.insertNth i`
dehomogenize to polynomials with leading coefficient one for `m`. -/
theorem IsReducedGroebnerBasis.monic_dehomogenize
    (hI : I.IsHomogeneous (homogeneousSubmodule _ R))
    (hG : (m.insertNth i).IsReducedGroebnerBasis G I) {g : MvPolynomial (Fin (n + 1)) R}
    (hg : g ∈ G) : m.Monic (dehomogenize i g) :=
  -- `homogeneousSubmodule` is by definition `weightedHomogeneousSubmodule` for the weight `1`
  -- (`weightedHomogeneousSubmodule_one`), so `hI` is the weighted homogeneity used here.
  (hG.monic g hg).dehomogenize_of_isHomogeneous (hG.isWeightedHomogeneous hI hg)

/-- **Dehomogenizing a Gröbner basis of a homogenization.** Let `J` be an ideal of
`A[X₀, …, Xₙ₋₁]` with homogenization `Jʰ` with respect to `Xᵢ`, and let `φ : A →+* R`. A Gröbner
basis of the extension of `Jʰ` along `φ`, for the order `m.insertNth i`, dehomogenizes to a Gröbner
basis for `m` of the extension of `J` along `φ`. For the reduced Gröbner basis, the
dehomogenizations have leading coefficient one by
`MonomialOrder.IsReducedGroebnerBasis.monic_dehomogenize`, since the extension of `Jʰ` is
homogeneous (`Ideal.IsHomogeneous.map_mvPolynomialMap`). -/
theorem IsGroebnerBasis.image_dehomogenize_of_homogenization {A : Type*} [CommRing A]
    (φ : A →+* R) {J : Ideal (MvPolynomial (Fin n) A)}
    (hG : (m.insertNth i).IsGroebnerBasis G
      ((J.homogenization i).toIdeal.map (MvPolynomial.map φ))) :
    m.IsGroebnerBasis (dehomogenize i '' G) (J.map (MvPolynomial.map φ)) := by
  rw [← Ideal.map_dehomogenize_map_homogenization φ]
  exact hG.image_dehomogenize ((J.homogenization i).isHomogeneous.map_mvPolynomialMap φ)

end MonomialOrder
