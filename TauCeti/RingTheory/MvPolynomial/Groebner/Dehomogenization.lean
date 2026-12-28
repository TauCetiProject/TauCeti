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

Consequently, if `G` is a Gröbner basis of an ideal `I` consisting of homogeneous
polynomials, then the dehomogenizations of the members of `G` form a Gröbner basis of the
dehomogenization of `I`, over any commutative ring. Every element of the dehomogenized ideal is
the dehomogenization of a homogeneous element of `I`, whose leading term is a combination of the
leading terms of `G`, and dehomogenizing this combination expresses the leading term of the
element. The order `m` need not be graded.

Applied to the homogenization `Jʰ` of an ideal `J` (`Ideal.homogenization`), after changing the
coefficients along `φ : A →+* R`, this dehomogenizes a reduced Gröbner basis of the extension of
`Jʰ` to a Gröbner basis of the extension of `J` with leading coefficients one. Over a chart of a
parameter space on which the homogenized ideal has a reduced Gröbner basis, this produces a monic
Gröbner basis of the original ideal.

## Main statements

* `MonomialOrder.degree_dehomogenize_of_isHomogeneous`,
  `MonomialOrder.leadingCoeff_dehomogenize_of_isHomogeneous`: dehomogenizing a homogeneous
  polynomial drops the `i`-th entry of its leading exponent and keeps its leading coefficient.
* `MonomialOrder.IsGroebnerBasis.image_dehomogenize`: a Gröbner basis consisting of homogeneous
  polynomials dehomogenizes to a Gröbner basis of the dehomogenized ideal.
* `MonomialOrder.IsReducedGroebnerBasis.isGroebnerBasis_image_dehomogenize_of_homogenization`: the
  reduced Gröbner basis of the extension of `Jʰ` along `φ` dehomogenizes to a Gröbner basis of the
  extension of `J` along `φ`, with leading coefficients one
  (`MonomialOrder.IsReducedGroebnerBasis.monic_dehomogenize`).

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
  refine m.toSyn.injective (le_antisymm ?_ (m.le_degree ?_))
  · refine m.degree_le_iff.2 fun c hc ↦ ?_
    obtain ⟨s, hs, rfl⟩ := exists_mem_support_of_mem_support_dehomogenize i hc
    exact m.le_of_insertNth_le i ((m.insertNth i).le_degree hs)
  · rwa [mem_support_iff, hcoeff, ← mem_support_iff]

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

end CommSemiring

variable [CommRing R] {I : Ideal (MvPolynomial (Fin (n + 1)) R)}
  {G : Set (MvPolynomial (Fin (n + 1)) R)}

/-- **Dehomogenizing a homogeneous Gröbner basis.** If `G` is a Gröbner basis of `I` for the order
`m.insertNth i` consisting of homogeneous polynomials, then the dehomogenizations of the members
of `G` form a Gröbner basis for `m` of the dehomogenization of `I`. -/
theorem IsGroebnerBasis.image_dehomogenize (hG : (m.insertNth i).IsGroebnerBasis G I)
    (hGh : ∀ g ∈ G, ∃ d, g.IsHomogeneous d) :
    m.IsGroebnerBasis (dehomogenize i '' G)
      (I.map (RingHomClass.toRingHom (dehomogenize (R := R) i))) := by
  -- `I` is generated by `G`, so it is homogeneous.
  have hI : I.IsHomogeneous (homogeneousSubmodule _ R) :=
    hG.ideal_eq_span ▸ Ideal.homogeneous_span _ _ fun g hg ↦ hGh g hg
  have hsub : dehomogenize i '' G ⊆ I.map (RingHomClass.toRingHom (dehomogenize (R := R) i)) := by
    rintro _ ⟨g, hg, rfl⟩
    exact Ideal.mem_map_of_mem (RingHomClass.toRingHom (dehomogenize (R := R) i)) (hG.subset hg)
  refine .mk hsub (le_antisymm ?_ (Ideal.span_mono (Set.image_mono hsub)))
  rw [Ideal.span_le]
  rintro _ ⟨f, hf, rfl⟩
  -- Lift `f` to a homogeneous element `q` of `I`; the leading term of `q` is a combination of the
  -- leading terms of `G`, and dehomogenizing that combination gives the leading term of `f`.
  obtain ⟨q, hqI, ⟨e, hq⟩, rfl⟩ := hI.exists_mem_isHomogeneous_dehomogenize_eq hf
  have hlt : (m.insertNth i).leadingTerm q ∈ Ideal.span ((m.insertNth i).leadingTerm '' G) :=
    hG.span_leadingTerm_image ▸ Ideal.subset_span ⟨q, hqI, rfl⟩
  have himage : RingHomClass.toRingHom (dehomogenize (R := R) i) ''
      ((m.insertNth i).leadingTerm '' G) = m.leadingTerm '' (dehomogenize i '' G) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun g hg ↦ ?_
    obtain ⟨d, hd⟩ := hGh g hg
    exact (leadingTerm_dehomogenize_of_isHomogeneous hd).symm
  rw [SetLike.mem_coe, leadingTerm_dehomogenize_of_isHomogeneous hq, ← himage, ← Ideal.map_span]
  exact Ideal.mem_map_of_mem _ hlt

/-- The members of a reduced Gröbner basis of a homogeneous ideal for the order `m.insertNth i`
dehomogenize to polynomials with leading coefficient one for `m`. -/
theorem IsReducedGroebnerBasis.monic_dehomogenize
    (hI : I.IsHomogeneous (homogeneousSubmodule _ R))
    (hG : (m.insertNth i).IsReducedGroebnerBasis G I) {g : MvPolynomial (Fin (n + 1)) R}
    (hg : g ∈ G) : m.Monic (dehomogenize i g) :=
  -- `homogeneousSubmodule` is by definition `weightedHomogeneousSubmodule` for the weight `1`
  -- (`weightedHomogeneousSubmodule_one`), so `hI` is the weighted homogeneity used here.
  (hG.monic g hg).dehomogenize_of_isHomogeneous (hG.isWeightedHomogeneous hI hg)

/-- The reduced Gröbner basis of a homogeneous ideal `I` for the order `m.insertNth i`
dehomogenizes to a Gröbner basis for `m` of the dehomogenization of `I`. -/
theorem IsReducedGroebnerBasis.isGroebnerBasis_image_dehomogenize
    (hI : I.IsHomogeneous (homogeneousSubmodule _ R))
    (hG : (m.insertNth i).IsReducedGroebnerBasis G I) :
    m.IsGroebnerBasis (dehomogenize i '' G)
      (I.map (RingHomClass.toRingHom (dehomogenize (R := R) i))) :=
  -- `homogeneousSubmodule` is by definition `weightedHomogeneousSubmodule` for the weight `1`
  -- (`weightedHomogeneousSubmodule_one`), so `hI` is the weighted homogeneity used here.
  hG.isGroebnerBasis.image_dehomogenize fun _ hg ↦ ⟨_, hG.isWeightedHomogeneous hI hg⟩

/-- **Dehomogenizing the reduced basis of a homogenization.** Let `J` be an ideal of
`A[X₀, …, Xₙ₋₁]` with homogenization `Jʰ` with respect to `Xᵢ`, and let `φ : A →+* R`. The reduced
Gröbner basis of the extension of `Jʰ` along `φ`, for the order `m.insertNth i`, dehomogenizes to
a Gröbner basis for `m` of the extension of `J` along `φ`. Its members have leading coefficient one
by `MonomialOrder.IsReducedGroebnerBasis.monic_dehomogenize`, since the extension of `Jʰ` is
homogeneous (`Ideal.IsHomogeneous.map_mvPolynomialMap`). -/
theorem IsReducedGroebnerBasis.isGroebnerBasis_image_dehomogenize_of_homogenization {A : Type*}
    [CommRing A] (φ : A →+* R) {J : Ideal (MvPolynomial (Fin n) A)}
    (hG : (m.insertNth i).IsReducedGroebnerBasis G
      ((J.homogenization i).toIdeal.map (MvPolynomial.map φ))) :
    m.IsGroebnerBasis (dehomogenize i '' G) (J.map (MvPolynomial.map φ)) := by
  rw [← Ideal.map_dehomogenize_map_homogenization φ]
  exact hG.isGroebnerBasis_image_dehomogenize
    ((J.homogenization i).isHomogeneous.map_mvPolynomialMap φ)

end MonomialOrder
