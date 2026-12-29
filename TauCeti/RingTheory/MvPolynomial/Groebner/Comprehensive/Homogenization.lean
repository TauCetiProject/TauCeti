/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.MonomialOrder.Homogenization
public import TauCeti.RingTheory.MvPolynomial.Groebner.Comprehensive.Stratum
public import TauCeti.RingTheory.MvPolynomial.Homogenization
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Groebner.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.CoefficientMap

/-!
# The canonical strata of an arbitrary polynomial ideal

Let `I` be an ideal of `A[σ]`. If `I` is homogeneous and `σ` is finite, the primes `p` of `A` whose
fibre ideals have given leading exponents form a locally closed subset of `Spec A`, and the
reduced Gröbner bases of these fibres come from the coordinate rings of basic conditions
(`MonomialOrder.exists_isChartNumerators_standardMonomialsStratum`). Without homogeneity this fails.
Montes and Wibmer refine the partition of `Spec A`: they homogenize `I` over `A` with a new variable
`t`, and compare the leading exponents of the fibres of the homogenized ideal `Iʰ`.

A monomial `X^b t^k` leads an element of the fibre of `Iʰ` at `p` exactly when `b` is the leading
exponent of the nonzero specialization at `p` of an element of `I` of total degree at most
`|b| + k`. So the refined strata can be described without homogenizing: for each `d`, let
`L d` be the set of leading exponents of the nonzero specializations at `p` of the elements of `I`
of total degree at most `d` (`MonomialOrder.truncatedLeadingExponents`). Two primes lie in the same
stratum if they have the same `L d` for every `d`. This definition does not depend on a numbering of
the variables or on the choice of a coordinate for `t`.

It matters that the total degree is bounded over `A`, before specializing. For `I = (a x + 1)`, with
`a ∈ p` a nonzerodivisor, the fibre ideal is the unit ideal, but `0 ∉ L 0`: the constant `1` is the
specialization of `a x + 1`, which has total degree `1`, and `I` contains no nonzero constant.

Over a finite set of variables, every stratum is locally closed, and it is covered by basic
conditions `(a, s)`, for `a` the ideal of the stratum, such that finitely many elements of `I` are
numerators of a reduced monic Gröbner basis of the extension of `I` to `(A ⧸ a)[1/s]`. The proof
dehomogenizes the reduced bases found on the strata of `Iʰ`.

## Main definitions

* `MonomialOrder.truncatedLeadingExponents m I p d`: the leading exponents of the nonzero
  specializations at `p` of the elements of `I` of total degree at most `d`.
* `MonomialOrder.truncatedLeadingExponentsStratum m I L`: the primes `p` with
  `m.truncatedLeadingExponents I p = L`.

## Main statements

* `MonomialOrder.dehomogenizeExponent_mem_truncatedLeadingExponents_iff`: the truncated leading
  exponents of `I` are the leading exponents of the fibres of the homogenization of `I`.
* `MonomialOrder.standardMonomials_fiberIdeal_eq_compl_iUnion`: the standard monomials of a fibre
  are determined by the truncated leading exponents, so each stratum
  `MonomialOrder.truncatedLeadingExponentsStratum` lies in one stratum
  `MonomialOrder.standardMonomialsStratum`.
* `MonomialOrder.truncatedLeadingExponents_eq_iff_of_isHomogeneous`: for a homogeneous ideal the two
  kinds of strata agree.
* `MonomialOrder.finite_range_truncatedLeadingExponents`: over a Noetherian ring, in finitely many
  variables, there are finitely many strata.
* `MonomialOrder.exists_isChartNumerators_truncatedLeadingExponentsStratum`: the reduced Gröbner
  bases on basic conditions covering a stratum.
* `MonomialOrder.isLocallyClosed_truncatedLeadingExponentsStratum`: the strata are locally closed.

## References

* Antonio Montes and Michael Wibmer, *Gröbner bases for polynomial systems with parameters*,
  J. Symbolic Comput. 45 (2010), 1391-1425, Lemma 9, Proposition 10 and Definition 11.
* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834 (arXiv:math/0608019v1).
-/

public section

open MvPolynomial Finsupp TauCeti

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ A : Type*} [CommRing A] {n : ℕ}

namespace MonomialOrder

/-- The leading exponents of the nonzero specializations, in the residue field of the prime `p` of
`A`, of the elements of `I` of total degree at most `d`. The total degree is measured over `A`,
before specializing. -/
def truncatedLeadingExponents (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ A))
    (p : PrimeSpectrum A) (d : ℕ) : Set (σ →₀ ℕ) :=
  {b | ∃ f ∈ I, f.totalDegree ≤ d ∧ map (algebraMap A p.asIdeal.ResidueField) f ≠ 0 ∧
    m.degree (map (algebraMap A p.asIdeal.ResidueField) f) = b}

/-- The *stratum* of `Spec A` attached to a polynomial ideal `I` over `A` and a family `L` of sets
of exponents: the primes `p` such that, for every `d`, the leading exponents of the nonzero
specializations at `p` of the elements of `I` of total degree at most `d` form the set `L d`. -/
def truncatedLeadingExponentsStratum (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ A))
    (L : ℕ → Set (σ →₀ ℕ)) : Set (PrimeSpectrum A) :=
  {p | m.truncatedLeadingExponents I p = L}

variable {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ A)} {p q : PrimeSpectrum A}
  {L : ℕ → Set (σ →₀ ℕ)} {b : σ →₀ ℕ} {d : ℕ}

theorem mem_truncatedLeadingExponents :
    b ∈ m.truncatedLeadingExponents I p d ↔
      ∃ f ∈ I, f.totalDegree ≤ d ∧ map (algebraMap A p.asIdeal.ResidueField) f ≠ 0 ∧
        m.degree (map (algebraMap A p.asIdeal.ResidueField) f) = b :=
  (Iff.rfl)

@[simp]
theorem mem_truncatedLeadingExponentsStratum :
    p ∈ m.truncatedLeadingExponentsStratum I L ↔ m.truncatedLeadingExponents I p = L :=
  (Iff.rfl)

/-- The leading exponents in total degree at most `d` have total degree at most `d`. -/
theorem degree_le_of_mem_truncatedLeadingExponents
    (hb : b ∈ m.truncatedLeadingExponents I p d) : b.degree ≤ d := by
  obtain ⟨f, -, hfd, hf0, rfl⟩ := mem_truncatedLeadingExponents.1 hb
  exact (le_totalDegree (m.degree_mem_support hf0)).trans ((totalDegree_map_le _ _).trans hfd)

/-- Raising the bound on the total degree gives more leading exponents. -/
theorem truncatedLeadingExponents_mono : Monotone (m.truncatedLeadingExponents I p) :=
  fun _ _ h _ ⟨f, hf, hfd, hfb⟩ ↦ ⟨f, hf, hfd.trans h, hfb⟩

/-- The leading exponents of a fibre ideal are those found in some total degree over `A`. -/
theorem standardMonomials_fiberIdeal_eq_compl_iUnion :
    m.standardMonomials (I.fiberIdeal p) = (⋃ d, m.truncatedLeadingExponents I p d)ᶜ := by
  ext b
  rw [← not_iff_not, notMem_standardMonomials_fiberIdeal_iff, Set.notMem_compl_iff, Set.mem_iUnion]
  exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨f.totalDegree, f, hf, le_rfl, h⟩, fun ⟨_, f, hf, _, h⟩ ↦ ⟨f, hf, h⟩⟩

/-- All the fibres over a stratum have the same standard monomials. -/
theorem truncatedLeadingExponentsStratum_subset_standardMonomialsStratum :
    m.truncatedLeadingExponentsStratum I L ⊆ m.standardMonomialsStratum I (⋃ d, L d)ᶜ :=
  fun p hp ↦ by
  rw [mem_standardMonomialsStratum, standardMonomials_fiberIdeal_eq_compl_iUnion,
    mem_truncatedLeadingExponentsStratum.1 hp]

/-! ### Homogeneous ideals -/

/-- For a homogeneous ideal, the leading exponents in total degree at most `d` are the leading
exponents of the fibre ideal of total degree at most `d`. -/
theorem mem_truncatedLeadingExponents_iff_of_isHomogeneous
    (hI : I.IsHomogeneous (homogeneousSubmodule σ A)) :
    b ∈ m.truncatedLeadingExponents I p d ↔
      b.degree ≤ d ∧ b ∉ m.standardMonomials (I.fiberIdeal p) := by
  refine ⟨fun hb ↦ ⟨degree_le_of_mem_truncatedLeadingExponents hb, ?_⟩, fun ⟨hbd, hb⟩ ↦ ?_⟩
  · rw [standardMonomials_fiberIdeal_eq_compl_iUnion, Set.notMem_compl_iff]
    exact Set.mem_iUnion.2 ⟨d, hb⟩
  · obtain ⟨f, hf, hfb, hf0, hfe⟩ :=
      (notMem_standardMonomials_fiberIdeal_iff_of_isHomogeneous hI).1 hb
    exact mem_truncatedLeadingExponents.2 ⟨f, hf, hfb.totalDegree_le.trans hbd, hf0, hfe⟩

/-- **Agreement for homogeneous ideals.** For a homogeneous ideal, two primes have the same
truncated leading exponents exactly when their fibre ideals have the same standard monomials. -/
theorem truncatedLeadingExponents_eq_iff_of_isHomogeneous
    (hI : I.IsHomogeneous (homogeneousSubmodule σ A)) :
    m.truncatedLeadingExponents I p = m.truncatedLeadingExponents I q ↔
      m.standardMonomials (I.fiberIdeal p) = m.standardMonomials (I.fiberIdeal q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [standardMonomials_fiberIdeal_eq_compl_iUnion, h]
  · ext d b
    rw [mem_truncatedLeadingExponents_iff_of_isHomogeneous hI,
      mem_truncatedLeadingExponents_iff_of_isHomogeneous hI, h]

/-- **Agreement for homogeneous ideals.** The stratum through a prime `q` is the stratum of the
standard monomials of the fibre ideal at `q`. -/
theorem truncatedLeadingExponentsStratum_eq_standardMonomialsStratum_of_isHomogeneous
    (hI : I.IsHomogeneous (homogeneousSubmodule σ A))
    (hq : q ∈ m.truncatedLeadingExponentsStratum I L) :
    m.truncatedLeadingExponentsStratum I L =
      m.standardMonomialsStratum I (m.standardMonomials (I.fiberIdeal q)) := by
  ext p
  rw [mem_truncatedLeadingExponentsStratum, ← mem_truncatedLeadingExponentsStratum.1 hq,
    mem_standardMonomialsStratum, truncatedLeadingExponents_eq_iff_of_isHomogeneous hI]

/-! ### Comparison with the homogenization -/

section Homogenization

variable (m I) (e : σ ≃ Fin n) (i : Fin (n + 1))

/-- **Leading exponents of the homogenization.** Number the variables by `e : σ ≃ Fin n` and
homogenize `I` with the new variable `Xᵢ`. An exponent `a` leads an element of the fibre at `p` of
the homogenization exactly when the exponent of the original variables in `a` leads the nonzero
specialization of an element of `I` of total degree at most `|a|`. -/
theorem dehomogenizeExponent_mem_truncatedLeadingExponents_iff {a : Fin (n + 1) →₀ ℕ} :
    dehomogenizeExponent e i a ∈ m.truncatedLeadingExponents I p a.degree ↔
      a ∉ (m.homogenization e i).standardMonomials
        (((I.map (RingHomClass.toRingHom (rename (R := A) e))).homogenization
          i).toIdeal.fiberIdeal p) := by
  set φ := algebraMap A p.asIdeal.ResidueField
  -- Specialization commutes with dehomogenization.
  have hmap (F : MvPolynomial (Fin (n + 1)) A) :
      map φ (rename e.symm (dehomogenize i F)) = rename e.symm (dehomogenize i (map φ F)) := by
    rw [map_rename, map_dehomogenize]
  rw [notMem_standardMonomials_fiberIdeal_iff_of_isHomogeneous (HomogeneousIdeal.isHomogeneous _),
    mem_truncatedLeadingExponents]
  constructor
  · rintro ⟨f, hf, hfd, hf0, hfa⟩
    obtain ⟨F, hF, hFf⟩ := exists_isHomogeneous_dehomogenize_eq i
      ((totalDegree_rename_le e f).trans hfd)
    obtain rfl : rename e.symm (dehomogenize i F) = f := by
      rw [hFf, rename_rename, e.symm_comp_self, rename_id_apply]
    rw [hmap] at hf0 hfa
    have hF0 : map φ F ≠ 0 := by
      intro h
      simp [h] at hf0
    refine ⟨F, (Ideal.mem_homogenization_iff_of_isHomogeneous hF).2 ?_, hF, hF0, ?_⟩
    · rw [hFf]
      exact Ideal.mem_map_of_mem _ hf
    · rw [degree_dehomogenize m e i (hF.map φ)] at hfa
      exact eq_of_dehomogenizeExponent_eq_of_degree_eq hfa <|
        ((hF.map φ).degree_eq_sum_deg_support
          ((m.homogenization e i).degree_mem_support hF0)).symm
  · rintro ⟨F, hFI, hF, hF0, hFa⟩
    refine ⟨rename e.symm (dehomogenize i F), ?_, ?_, ?_, ?_⟩
    · obtain ⟨f, hf, hfF⟩ := (Ideal.mem_map_iff_of_surjective _
        (rename_surjective e e.surjective)).1 (Ideal.dehomogenize_mem_of_mem_homogenization hFI)
      rw [← hfF]
      simpa [rename_rename] using hf
    · exact (totalDegree_rename_le _ _).trans
        ((totalDegree_dehomogenize_le i F).trans hF.totalDegree_le)
    · rw [hmap]
      exact (map_ne_zero_iff _ (rename_injective _ e.symm.injective)).2
        (dehomogenize_ne_zero_of_isHomogeneous i (hF.map φ) hF0)
    · rw [hmap, degree_dehomogenize m e i (hF.map φ), hFa]

/-- Two primes have the same truncated leading exponents exactly when the fibres at these primes of
the homogenization of `I` have the same standard monomials. -/
theorem truncatedLeadingExponents_eq_iff_standardMonomials_homogenization :
    m.truncatedLeadingExponents I p = m.truncatedLeadingExponents I q ↔
      (m.homogenization e i).standardMonomials
          (((I.map (RingHomClass.toRingHom (rename (R := A) e))).homogenization
            i).toIdeal.fiberIdeal p) =
        (m.homogenization e i).standardMonomials
          (((I.map (RingHomClass.toRingHom (rename (R := A) e))).homogenization
            i).toIdeal.fiberIdeal q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext a
    rw [← not_iff_not, ← dehomogenizeExponent_mem_truncatedLeadingExponents_iff, h,
      dehomogenizeExponent_mem_truncatedLeadingExponents_iff]
  · ext d b
    by_cases hbd : b.degree ≤ d
    · obtain ⟨a, rfl, rfl⟩ := exists_dehomogenizeExponent_eq e i b hbd
      rw [dehomogenizeExponent_mem_truncatedLeadingExponents_iff, h,
        dehomogenizeExponent_mem_truncatedLeadingExponents_iff]
    · exact iff_of_false (fun hb ↦ hbd (degree_le_of_mem_truncatedLeadingExponents hb))
        fun hb ↦ hbd (degree_le_of_mem_truncatedLeadingExponents hb)

variable {m I}

/-- The stratum of `I` through `q` is the stratum through `q` of the homogenization of `I`. -/
theorem truncatedLeadingExponentsStratum_eq_standardMonomialsStratum_homogenization
    (hq : q ∈ m.truncatedLeadingExponentsStratum I L) :
    m.truncatedLeadingExponentsStratum I L =
      (m.homogenization e i).standardMonomialsStratum
        ((I.map (RingHomClass.toRingHom (rename (R := A) e))).homogenization i).toIdeal
        ((m.homogenization e i).standardMonomials
          (((I.map (RingHomClass.toRingHom (rename (R := A) e))).homogenization
            i).toIdeal.fiberIdeal q)) := by
  ext p
  rw [mem_truncatedLeadingExponentsStratum, ← mem_truncatedLeadingExponentsStratum.1 hq,
    mem_standardMonomialsStratum,
    truncatedLeadingExponents_eq_iff_standardMonomials_homogenization m I e i]

end Homogenization

/-! ### The strata in finitely many variables -/

variable (m I) in
/-- Over a Noetherian ring, in finitely many variables, there are only finitely many nonempty
strata. -/
theorem finite_range_truncatedLeadingExponents [IsNoetherianRing A] [Finite σ] :
    (Set.range (m.truncatedLeadingExponents I)).Finite := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have h := finite_range_standardMonomials_fiberIdeal (m.homogenization e 0)
    ((I.map (RingHomClass.toRingHom (rename (R := A) e))).homogenization 0).toIdeal
  -- By the comparison with the homogenization, `L` is a function of its standard monomials.
  have hf : Function.FactorsThrough (m.truncatedLeadingExponents I) _ :=
    fun p q ↦ (truncatedLeadingExponents_eq_iff_standardMonomials_homogenization m I e 0).2
  exact (h.image (Function.extend _ (m.truncatedLeadingExponents I) fun _ _ ↦ ∅)).subset <|
    Set.range_subset_iff.2 fun p ↦ ⟨_, Set.mem_range_self p, hf.extend_apply _ p⟩

/-- Let `c` carry numerators of a reduced Gröbner basis of the homogenization of `I`. Then the
extension of `I` to the coordinate ring of `c` has a reduced Gröbner basis. -/
private theorem exists_isReducedGroebnerBasis_of_homogenization (e : σ ≃ Fin n) (i : Fin (n + 1))
    {c : BasicCondition A} {G : Set (MvPolynomial (Fin (n + 1)) A)}
    (hG : c.IsChartNumerators (m.homogenization e i)
      ((I.map (RingHomClass.toRingHom (rename (R := A) e))).homogenization i).toIdeal G) :
    ∃ H, m.IsReducedGroebnerBasis H (I.map (map c.coefficientMap)) := by
  obtain ⟨H, hH, -⟩ := BasicCondition.isChartNumerators_iff.1 hG
  set J := (I.map (RingHomClass.toRingHom (rename (R := A) e))).homogenization i
  have hJ : (J.toIdeal.map (map c.coefficientMap)).IsHomogeneous (homogeneousSubmodule _ _) := by
    rw [← c.algebraMap_eq_coefficientMap]
    exact Ideal.isHomogeneous_map_map_algebraMap _ J.isHomogeneous
  have hHhom (q) (hq : q ∈ H) : ∃ d, q.IsHomogeneous d :=
    ⟨_, hH.isWeightedHomogeneous (w := 1) hJ hq⟩
  have hdeh := hH.isGroebnerBasis.dehomogenize hHhom
    fun q hq _ ↦ (hH.monic q hq).isUnit_leadingCoeff
  -- Dehomogenizing the extension of the homogenization gives the extension of `I`.
  have hJI : ((J.toIdeal.map (map c.coefficientMap)).map
      (RingHomClass.toRingHom (dehomogenize i))).map (RingHomClass.toRingHom (rename e.symm)) =
        I.map (map c.coefficientMap) := by
    have h₁ : (RingHomClass.toRingHom (dehomogenize i)).comp (map c.coefficientMap) =
        (map c.coefficientMap).comp (RingHomClass.toRingHom (dehomogenize (R := A) i)) :=
      RingHom.ext fun f ↦ (map_dehomogenize c.coefficientMap i f).symm
    have h₂ : ((RingHomClass.toRingHom (rename e.symm)).comp (map c.coefficientMap)).comp
        (RingHomClass.toRingHom (rename (R := A) e)) = map c.coefficientMap :=
      RingHom.ext fun f ↦ by simp [map_rename, rename_rename]
    rw [Ideal.map_map (I := J.toIdeal), h₁, ← Ideal.map_map, Ideal.map_dehomogenize_homogenization,
      Ideal.map_map, Ideal.map_map, h₂]
  rw [hJI] at hdeh
  refine hdeh.exists_isReducedGroebnerBasis ?_
  rintro _ ⟨q, hq, rfl⟩ _
  obtain ⟨d, hd⟩ := hHhom q hq
  rw [leadingCoeff_dehomogenize m e i hd]
  exact (hH.monic q hq).isUnit_leadingCoeff

/-- **Reduced Gröbner bases on the strata.** Let `I` be an ideal of `A[σ]`, with `σ` finite, and let
`S` be one of its strata. Every `q ∈ S` lies on a basic condition `c = (a, s)` contained in `S`,
with `a` the ideal of the elements of `A` vanishing on `S`, such that finitely many elements of `I`
are numerators of a reduced monic Gröbner basis of the extension of `I` to the coordinate ring
`(A ⧸ a)[1/s]` (see `TauCeti.BasicCondition.isChartNumerators_iff`). -/
theorem exists_isChartNumerators_truncatedLeadingExponentsStratum [Finite σ]
    (hq : q ∈ m.truncatedLeadingExponentsStratum I L) :
    ∃ c : BasicCondition A,
      c.equations = PrimeSpectrum.vanishingIdeal (m.truncatedLeadingExponentsStratum I L) ∧
      q ∈ c.carrier ∧ c.carrier ⊆ m.truncatedLeadingExponentsStratum I L ∧
      ∃ G : Finset (MvPolynomial σ A), (G : Set (MvPolynomial σ A)) ⊆ I ∧
        c.IsChartNumerators m I G := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  rw [truncatedLeadingExponentsStratum_eq_standardMonomialsStratum_homogenization e 0 hq]
  set K := (I.map (RingHomClass.toRingHom (rename (R := A) e))).homogenization 0
  obtain ⟨c, hc, hqc, hcS, G, -, hG⟩ := exists_isChartNumerators_standardMonomialsStratum
    K.isHomogeneous (mem_standardMonomialsStratum.2 rfl)
  obtain ⟨H, hH⟩ := exists_isReducedGroebnerBasis_of_homogenization e 0 hG
  obtain ⟨N, G', hG'I, hG'⟩ := hH.exists_isChartNumerators hH.finite
  exact ⟨⟨c.equations, c.inequation ^ (N + 1)⟩, hc, by rwa [c.carrier_pow_succ],
    by rwa [c.carrier_pow_succ], G', hG'I, hG'⟩

/-- **The strata of an arbitrary ideal are locally closed.** For an ideal of `A[σ]`, with `σ`
finite, the primes with given truncated leading exponents form a locally closed subset of
`Spec A`. -/
theorem isLocallyClosed_truncatedLeadingExponentsStratum [Finite σ] :
    IsLocallyClosed (m.truncatedLeadingExponentsStratum I L) := by
  obtain h | ⟨q, hq⟩ := (m.truncatedLeadingExponentsStratum I L).eq_empty_or_nonempty
  · rw [h]
    exact isOpen_empty.isLocallyClosed
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  rw [truncatedLeadingExponentsStratum_eq_standardMonomialsStratum_homogenization e 0 hq]
  exact isLocallyClosed_standardMonomialsStratum (HomogeneousIdeal.isHomogeneous _)

end MonomialOrder
