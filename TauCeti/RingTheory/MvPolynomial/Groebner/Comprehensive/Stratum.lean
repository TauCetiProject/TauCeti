/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Groebner.Comprehensive.Parametric
public import TauCeti.RingTheory.MvPolynomial.Groebner.Comprehensive.System
public import TauCeti.RingTheory.MvPolynomial.Groebner.Fiber
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.MvPolynomial.Localization
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.MvPolynomial.Groebner.ReducedNormalForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The stratification of the parameters by leading exponents

Let `I` be an ideal of `A[σ]`, with fibre ideals `Iₚ` in `κ(p)[σ]` for the primes `p` of `A`. The
leading exponents of `Iₚ` change with `p`. This file studies the partition of `Spec A` into the
classes of primes whose fibre ideals have the same leading exponents, or equivalently the same
standard monomials, since the standard monomials are the exponents that are not leading
(`MonomialOrder.image_degree_eq_compl_standardMonomials`). The class attached to a set `E` of
exponents is `MonomialOrder.standardMonomialsStratum m I E`, the set of primes `p` for which `E` is
the set of standard monomials of `Iₚ`.

For `A` Noetherian and `σ` finite, only finitely many classes are nonempty, and each of them is
constructible. For a homogeneous ideal in finitely many variables much more is true, over every
commutative ring `A`: each class `S` is locally closed, and every prime of `S` has a neighbourhood
`V(a) ∩ D(s)` in `S`, where `a` is the ideal of the elements of `A` vanishing on `S`, such that the
extension of `I` to `(A ⧸ a)[1/s]` has a reduced monic Gröbner basis. So over the reduced locally
closed subset `S` the reduced Gröbner bases of the fibres vary regularly. Homogeneity is necessary:
for `I = (a x + 1, b x + 1)` over `k[a, b]` the class of the primes whose fibre ideal is the unit
ideal is not locally closed (see
`TauCeti.Examples.NonLocallyClosedStratum.not_isLocallyClosed_standardMonomialsStratum_empty`).

The proof for homogeneous ideals works at one prime `q` of `S` at a time. A nonstandard exponent `e`
of `I_q` is the leading exponent of the specialization of a form in `I`. Dividing by these forms in
the finitely generated module of forms of degree `|e|` over the local ring `A_q`, and clearing
denominators, gives an element of `I` whose coefficient at `e` does not vanish at `q` and whose
other exponents are standard. At a prime `p` of `S` no nonzero element of `Iₚ` is supported on the
standard monomials. Since `a` is the intersection of the primes of `S`, the same holds over
`(A ⧸ a)[1/s]`, and the elements for the minimal nonstandard exponents `e` form, up to units, the
reduced Gröbner basis there.

## Main definitions

* `MonomialOrder.standardMonomialsStratum`: the primes of `A` at which the fibre ideal of `I` has a
  given set of standard monomials.

## Main statements

* `MonomialOrder.finite_range_standardMonomials_fiberIdeal` and
  `MonomialOrder.isConstructible_standardMonomialsStratum`: over a Noetherian ring, in finitely many
  variables, there are finitely many nonempty strata, and they are constructible.
* `MonomialOrder.notMem_standardMonomials_fiberIdeal_iff_of_isHomogeneous`: the leading exponents of
  the fibres of a homogeneous ideal are those of the nonzero specializations of its forms.
* `MonomialOrder.exists_isChartNumerators_standardMonomialsStratum`: for a homogeneous ideal in
  finitely many variables, the strata carry reduced monic Gröbner bases on basic charts.
* `MonomialOrder.isParametric_standardMonomialsStratum`: these bases give a parametric family
  indexed by the minimal nonstandard monomials.
* `MonomialOrder.isLocallyClosed_standardMonomialsStratum`: for a homogeneous ideal in finitely
  many variables, the strata are locally closed.

## References

* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834 (arXiv:math/0608019v1), Theorem 12, for Noetherian `A`. The proof there
  is different.
* Antonio Montes and Michael Wibmer, *Gröbner bases for polynomial systems with parameters*,
  J. Symbolic Comput. 45 (2010), 1391-1425, Theorems 7 and 8.
-/

public section

open MvPolynomial TauCeti

variable {σ A : Type*} [CommRing A]

attribute [local instance] MvPolynomial.gradedAlgebra algebraMvPolynomial

namespace MonomialOrder

/-- The *stratum* of `Spec A` attached to a polynomial ideal `I` over `A` and a set `E` of
exponents: the primes `p` such that `E` is the set of standard monomials of the fibre ideal of `I`
at `p`, that is, such that the leading exponents of the fibre ideal are the exponents outside `E`.
-/
def standardMonomialsStratum (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ A))
    (E : Set (σ →₀ ℕ)) : Set (PrimeSpectrum A) :=
  {p | m.standardMonomials (I.fiberIdeal p) = E}

variable {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ A)} {E : Set (σ →₀ ℕ)}
  {p q : PrimeSpectrum A}

@[simp]
theorem mem_standardMonomialsStratum :
    p ∈ m.standardMonomialsStratum I E ↔ m.standardMonomials (I.fiberIdeal p) = E :=
  (Iff.rfl)

/-- A prime lies in the stratum of `E` exactly when the leading exponents of the nonzero elements of
the fibre ideal are the exponents outside `E`. -/
theorem mem_standardMonomialsStratum_iff_image_degree_eq :
    p ∈ m.standardMonomialsStratum I E ↔
      m.degree '' {f | f ∈ I.fiberIdeal p ∧ f ≠ 0} = Eᶜ := by
  rw [mem_standardMonomialsStratum, image_degree_eq_compl_standardMonomials, compl_inj_iff]

/-- If a basic condition `c` carries numerators of a reduced Gröbner basis and has one prime in a
stratum, then all its primes lie in that stratum. -/
theorem _root_.TauCeti.BasicCondition.IsChartNumerators.carrier_subset_standardMonomialsStratum
    {c : BasicCondition A} {G : Set (MvPolynomial σ A)} (hG : c.IsChartNumerators m I G)
    (hq : q ∈ m.standardMonomialsStratum I E) (hqc : q ∈ c.carrier) :
    c.carrier ⊆ m.standardMonomialsStratum I E := fun p hp ↦ by
  rw [mem_standardMonomialsStratum] at hq ⊢
  rw [hG.standardMonomials_fiberIdeal hp, ← hG.standardMonomials_fiberIdeal hqc, hq]

/-! ### Arbitrary ideals over a Noetherian ring -/

section Noetherian

variable [IsNoetherianRing A] [Finite σ]

variable (m I) in
/-- Over a Noetherian ring, in finitely many variables, the fibre ideals of a polynomial ideal have
only finitely many different sets of standard monomials. -/
theorem finite_range_standardMonomials_fiberIdeal :
    (Set.range fun p ↦ m.standardMonomials (I.fiberIdeal p)).Finite := by
  obtain ⟨n, b, hcov, -, hb⟩ := GroebnerSystemBranch.exists_disjoint_system m I
  refine (Set.finite_range fun i ↦
    m.standardMonomials (I.map (map (b i).condition.coefficientMap))).subset ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨i, hi⟩ := hcov p
  exact ⟨i, ((hb i).2.standardMonomials_fiberIdeal hi).symm⟩

/-- Over a Noetherian ring, in finitely many variables, the strata of a polynomial ideal are
constructible. -/
theorem isConstructible_standardMonomialsStratum :
    Topology.IsConstructible (m.standardMonomialsStratum I E) := by
  obtain ⟨n, b, hcov, -, hb⟩ := GroebnerSystemBranch.exists_disjoint_system m I
  -- The stratum is the union of the branches that meet it.
  have : m.standardMonomialsStratum I E = ⋃ i ∈ {i | ((b i).condition.carrier ∩
      m.standardMonomialsStratum I E).Nonempty}, (b i).condition.carrier := by
    refine Set.Subset.antisymm (fun p hp ↦ ?_) (Set.iUnion₂_subset fun i ⟨q, hqi, hq⟩ ↦
      (hb i).2.carrier_subset_standardMonomialsStratum hq hqi)
    obtain ⟨i, hi⟩ := hcov p
    exact Set.mem_iUnion₂.2 ⟨i, ⟨p, hi, hp⟩, hi⟩
  rw [this]
  exact .biUnion (Set.toFinite _) fun i _ ↦
    (b i).condition.isConstructible_carrier (IsNoetherian.noetherian _)

end Noetherian

/-! ### Homogeneous ideals -/

/-- **Leading exponents of the fibres of a homogeneous ideal.** The leading exponents of the fibre
ideal at `q` of a homogeneous ideal `I` are those of the nonzero specializations of the forms in
`I`, and a leading exponent `e` comes from a form of degree `|e|`. -/
theorem notMem_standardMonomials_fiberIdeal_iff_of_isHomogeneous
    (hI : I.IsHomogeneous (homogeneousSubmodule σ A)) {e : σ →₀ ℕ} :
    e ∉ m.standardMonomials (I.fiberIdeal q) ↔
      ∃ f ∈ I, f.IsHomogeneous e.degree ∧ map (algebraMap A q.asIdeal.ResidueField) f ≠ 0 ∧
        m.degree (map (algebraMap A q.asIdeal.ResidueField) f) = e := by
  classical
  rw [notMem_standardMonomials_fiberIdeal_iff]
  refine ⟨?_, fun ⟨f, hf, _, h⟩ ↦ ⟨f, hf, h⟩⟩
  rintro ⟨f, hf, hf0, rfl⟩
  set φ := algebraMap A q.asIdeal.ResidueField
  set e := m.degree (map φ f)
  -- Pass to the homogeneous component containing the leading monomial.
  have hcomp : map φ (homogeneousComponent e.degree f) =
      weightedHomogeneousComponent (1 : σ → ℕ) (Finsupp.weight (1 : σ → ℕ) e) (map φ f) := by
    rw [MvPolynomial.map_homogeneousComponent, homogeneousComponent, Finsupp.degree_eq_weight_one,
      Pi.one_def]
  refine ⟨homogeneousComponent e.degree f, homogeneousComponent_mem_of_mem hI hf _,
    homogeneousComponent_isHomogeneous _ _, ne_zero_iff.2 ⟨e, ?_⟩, ?_⟩
  · rw [coeff_map, coeff_homogeneousComponent, ite_eq_left rfl, ← coeff_map]
    exact m.leadingCoeff_ne_zero_iff.2 hf0
  · rw [hcomp, degree_weightedHomogeneousComponent_weight_degree]

/-- Let `e` be a nonstandard exponent of the fibre ideal at `q` of a homogeneous ideal `I`. Then `I`
contains a polynomial whose coefficient at `e` does not vanish at `q` and whose other exponents are
standard monomials of the fibre ideal at `q`. -/
private theorem exists_mem_coeff_notMem [Finite σ] (hI : I.IsHomogeneous (homogeneousSubmodule σ A))
    {e : σ →₀ ℕ} (he : e ∉ m.standardMonomials (I.fiberIdeal q)) :
    ∃ f ∈ I, f.coeff e ∉ q.asIdeal ∧
      ∀ c ∈ f.support, c ≠ e → c ∈ m.standardMonomials (I.fiberIdeal q) := by
  classical
  set E := m.standardMonomials (I.fiberIdeal q)
  let L := Localization.AtPrime q.asIdeal
  -- Over the local ring at `q`, the monomial `X^e` is congruent to a standard remainder `r`.
  have hunit (a : A) (ha : IsUnit (algebraMap A q.asIdeal.ResidueField a)) :
      IsUnit (algebraMap A L a) :=
    IsLocalization.map_units L (M := q.asIdeal.primeCompl)
      ⟨a, fun h ↦ ha.ne_zero (Ideal.algebraMap_residueField_eq_zero.2 h)⟩
  have hdiv := map_homogeneousSubmodule_eq_map_restrictSupport
    (algebraMap A q.asIdeal.ResidueField) I m (W := Eᶜ)
    (fun _ hc ↦ by
      obtain ⟨g, hg, hgc, hg0, rfl⟩ :=
        (notMem_standardMonomials_fiberIdeal_iff_of_isHomogeneous hI).1 hc
      exact ⟨g, hg, rfl, hgc, m.degree_mem_support hg0⟩) (algebraMap A L) hunit
    (I := I.map (map (algebraMap A L))) (fun f hf ↦ Ideal.mem_map_of_mem _ hf) e.degree
  obtain ⟨r, hr, hre⟩ := hdiv.le ⟨monomial e 1, isHomogeneous_monomial 1 rfl, rfl⟩
  have hre' : monomial e 1 - r ∈ I.map (map (algebraMap A L)) := Ideal.Quotient.eq.1 hre.symm
  have hrE (c) (hc : c ∉ E) : r.coeff c = 0 := by
    by_contra h
    exact ((mem_restrictSupport_iff L).1 hr (mem_support_iff.2 h)).2 hc
  -- Clear the denominators of `X^e - r`.
  obtain ⟨s, hs, h⟩ := exists_map_eq_C_mul_of_subset_map (M := q.asIdeal.primeCompl)
    (Set.finite_singleton _) (Set.singleton_subset_iff.2 hre')
  obtain ⟨f, hf, hfr⟩ := h _ rfl
  -- The nonstandard coefficients of `f` other than the one at `e` vanish over `L`; kill them.
  let b : MvPolynomial σ A := ∑ c ∈ f.support with c ≠ e ∧ c ∉ E, monomial c (f.coeff c)
  have hbcoeff (c) (hce : c ≠ e) (hcE : c ∉ E) : b.coeff c = f.coeff c := by
    by_cases h : f.coeff c = 0 <;> simp [b, coeff_monomial, h, hce, hcE]
  have hb : map (algebraMap A L) b = 0 := by
    refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun c hc ↦ ?_)
    obtain ⟨-, hce, hcE⟩ := Finset.mem_filter.1 hc
    rw [map_monomial, ← coeff_map, hfr, coeff_C_mul]
    simp [hce, hrE c hcE]
  rw [← algebraMap_def,
    IsLocalization.map_eq_zero_iff (q.asIdeal.primeCompl.map (C (σ := σ)))] at hb
  obtain ⟨⟨_, t, ht, rfl⟩, htb⟩ := hb
  refine ⟨C t * f, I.mul_mem_left _ hf, ?_, fun c hc hce ↦ by_contra fun hcE ↦ ?_⟩
  · -- Over `L` the coefficient of `f` at `e` is the unit `s`.
    have hfe : algebraMap A L (f.coeff e) = algebraMap A L s := by
      rw [← coeff_map, hfr, coeff_C_mul]
      simp [hrE e he]
    rw [coeff_C_mul]
    refine fun h ↦ (q.isPrime.mem_or_mem h).elim ht fun h ↦ ?_
    have h1 : ¬ IsUnit (algebraMap A L (f.coeff e)) := fun hu ↦
      ((IsLocalization.AtPrime.isUnit_to_map_iff L q.asIdeal _).1 hu) h
    exact h1 (hfe ▸ IsLocalization.map_units L (⟨s, hs⟩ : q.asIdeal.primeCompl))
  · refine mem_support_iff.1 hc ?_
    rw [coeff_C_mul, ← hbcoeff c hce hcE, ← coeff_C_mul, htb]
    simp

/-- Over a chart of the stratum of `E` with its reduced structure, no nonzero element of the
extension of `I` is supported on `E`. -/
private theorem eq_zero_of_mem_of_mem_restrictSupport {c : BasicCondition A}
    (hc : c.equations = PrimeSpectrum.vanishingIdeal (m.standardMonomialsStratum I E))
    {r : MvPolynomial σ c.coordinateRing} (hr : r ∈ I.map (map c.coefficientMap))
    (hrE : r ∈ restrictSupport c.coordinateRing E) : r = 0 := by
  ext a
  refine c.eq_zero_of_forall_toResidueField_eq_zero hc fun p hp hpc ↦ ?_
  have h0 : map (c.toResidueField p hpc) r = 0 := by
    refine Submodule.disjoint_def.1 (disjoint_restrictSupport_standardMonomials m (I.fiberIdeal p))
      _ ?_ ?_
    · rw [mem_standardMonomialsStratum.1 hp]
      exact map_mem_restrictSupport _ hrE
    · rw [Submodule.restrictScalars_mem, BasicCondition.fiberIdeal_eq_map_toResidueField hpc]
      exact Ideal.mem_map_of_mem _ hr
  rw [← coeff_map, h0]
  simp

/-- Let `f ∈ I` have all its exponents other than `e` in `E`. Then the coefficients of `f` at
exponents larger than `e` vanish on the stratum of `E`. -/
private theorem coeff_mem_vanishingIdeal {e c : σ →₀ ℕ} {f : MvPolynomial σ A} (hf : f ∈ I)
    (htail : ∀ a ∈ f.support, a ≠ e → a ∈ E) (hc : m.toSyn e < m.toSyn c) :
    f.coeff c ∈ PrimeSpectrum.vanishingIdeal (m.standardMonomialsStratum I E) := by
  refine (PrimeSpectrum.mem_vanishingIdeal _ _).2 fun p hp ↦ ?_
  rw [← Ideal.algebraMap_residueField_eq_zero, ← coeff_map]
  set F := map (algebraMap A p.asIdeal.ResidueField) f
  obtain h0 | h0 := eq_or_ne F 0
  · simp [h0]
  -- The leading exponent of the specialization is not in `E`, so it is `e`.
  refine m.coeff_eq_zero_of_lt (lt_of_eq_of_lt (congrArg m.toSyn (by_contra fun hne ↦ ?_)) hc)
  refine ne_degree_of_mem_standardMonomials (m := m) ?_ (I.map_mem_fiberIdeal p hf) h0 rfl
  rw [mem_standardMonomialsStratum.1 hp]
  exact htail _ (support_map_subset _ _ (m.degree_mem_support h0)) hne

/-- For each minimal exponent `e` outside `E`, let `f e ∈ I` have all its exponents other than `e`
in `E`. On the chart of the stratum of `E` where the coefficients of the `f e` at `e` are
invertible, multiples of the `f e` are numerators of a reduced Gröbner basis. -/
private theorem isChartNumerators_of_tail [DecidableEq (σ →₀ ℕ)]
    (hE : IsLowerSet E) {D : Finset (σ →₀ ℕ)}
    (hD : ∀ e, e ∈ D ↔ Minimal (· ∉ E) e) {f : (σ →₀ ℕ) → MvPolynomial σ A}
    (hf : ∀ e ∈ D, f e ∈ I) (htail : ∀ e ∈ D, ∀ a ∈ (f e).support, a ≠ e → a ∈ E)
    {c : BasicCondition A} [Nontrivial c.coordinateRing]
    (hc : c.equations = PrimeSpectrum.vanishingIdeal (m.standardMonomialsStratum I E))
    (hs : c.inequation = ∏ e ∈ D, (f e).coeff e) :
    c.IsChartNumerators m I ((fun e ↦ C (∏ e' ∈ D.erase e, (f e').coeff e') * f e) '' D) := by
  have hDset : (D : Set (σ →₀ ℕ)) = {e | Minimal (· ∉ E) e} := Set.ext hD
  -- Over the chart, `f e` divided by its unit coefficient at `e` is a basis element.
  have hu (e) (he : e ∈ D) : IsUnit (c.coefficientMap ((f e).coeff e)) :=
    isUnit_of_dvd_unit (map_dvd _ (hs ▸ Finset.dvd_prod_of_mem (fun e ↦ (f e).coeff e) he))
      c.isUnit_coefficientMap_inequation
  choose! u hu using hu
  let g (e : σ →₀ ℕ) : MvPolynomial σ c.coordinateRing :=
    C (↑(u e)⁻¹ : c.coordinateRing) * map c.coefficientMap (f e)
  have hg (e a) : (g e).coeff a = ↑(u e)⁻¹ * c.coefficientMap ((f e).coeff a) := by
    simp only [g, coeff_C_mul, coeff_map]
  refine BasicCondition.isChartNumerators_iff.2 ⟨g '' {e | Minimal (· ∉ E) e},
    isReducedGroebnerBasis_image_minimal hE (fun e he ↦ ?_) (fun e he ↦ ?_)
      (fun e he a ha hae ↦ ?_)
      fun r hr hrE ↦ eq_zero_of_mem_of_mem_restrictSupport hc hr hrE, ?_⟩
  · exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hf e ((hD e).2 he)))
  · rw [hg, ← hu e ((hD e).2 he), Units.inv_mul]
  · have ha0 : c.coefficientMap ((f e).coeff a) ≠ 0 := fun h0 ↦
      mem_support_iff.1 ha (by rw [hg, h0, mul_zero])
    have htail := htail e ((hD e).2 he)
    refine ⟨htail a (mem_support_iff.2 fun h0 ↦ ha0 (by rw [h0, map_zero])) hae,
      not_lt.1 fun hlt ↦ ha0 (c.coefficientMap_eq_zero_of_mem ?_)⟩
    exact hc ▸ coeff_mem_vanishingIdeal (hf e ((hD e).2 he)) htail hlt
  · rw [← hDset, Set.image_image, Set.image_image]
    refine Set.image_congr fun e he ↦ ?_
    have hse : c.coefficientMap c.inequation =
        u e * c.coefficientMap (∏ e' ∈ D.erase e, (f e').coeff e') := by
      rw [hu e he, ← map_mul, Finset.mul_prod_erase D (fun e ↦ (f e).coeff e) he]
      exact congrArg _ hs
    rw [map_mul, map_C, hse, ← mul_assoc, ← C_mul, mul_right_comm, Units.mul_inv, one_mul]

/-- **Reduced Gröbner bases on the strata of a homogeneous ideal.** Let `I` be a homogeneous ideal
of `A[σ]`, with `σ` finite, and let `S` be one of its strata. Every `q ∈ S` lies on a basic
condition `c = (a, s)` contained in `S`, with `a` the ideal of the elements of `A` vanishing on `S`,
such that finitely many elements of `I` are numerators of a reduced monic Gröbner basis of the
extension of `I` to the coordinate ring `(A ⧸ a)[1/s]` (see
`TauCeti.BasicCondition.isChartNumerators_iff`). -/
theorem exists_isChartNumerators_standardMonomialsStratum [Finite σ]
    (hI : I.IsHomogeneous (homogeneousSubmodule σ A)) (hq : q ∈ m.standardMonomialsStratum I E) :
    ∃ c : BasicCondition A,
      c.equations = PrimeSpectrum.vanishingIdeal (m.standardMonomialsStratum I E) ∧
      q ∈ c.carrier ∧ c.carrier ⊆ m.standardMonomialsStratum I E ∧
      ∃ G : Finset (MvPolynomial σ A), (G : Set (MvPolynomial σ A)) ⊆ I ∧
        c.IsChartNumerators m I G := by
  classical
  have hE := mem_standardMonomialsStratum.1 hq
  have hfin : {e | Minimal (· ∉ E) e}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hD (e) : e ∈ hfin.toFinset ↔ Minimal (· ∉ E) e := hfin.mem_toFinset
  have hex (e) (he : e ∈ hfin.toFinset) := exists_mem_coeff_notMem (m := m) (q := q) hI
    (hE.symm ▸ ((hD e).1 he).prop)
  rw [hE] at hex
  choose! f hfI hfe hftail using hex
  set c : BasicCondition A := ⟨PrimeSpectrum.vanishingIdeal (m.standardMonomialsStratum I E),
    ∏ e ∈ hfin.toFinset, (f e).coeff e⟩
  have hqc : q ∈ c.carrier := by
    refine BasicCondition.mem_carrier.2
      ⟨fun a ha ↦ (PrimeSpectrum.mem_vanishingIdeal _ a).1 ha q hq, fun h ↦ ?_⟩
    obtain ⟨e, he, h⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hfe e he h
  have : Nontrivial c.coordinateRing := (c.toResidueField q hqc).domain_nontrivial
  have hG : c.IsChartNumerators m I _ := isChartNumerators_of_tail
    (hE ▸ m.isLowerSet_standardMonomials _) hD hfI hftail rfl rfl
  refine ⟨c, rfl, hqc, hG.carrier_subset_standardMonomialsStratum hq hqc,
    hfin.toFinset.image _, ?_, by rwa [Finset.coe_image]⟩
  rw [Finset.coe_image, Set.image_subset_iff]
  exact fun e he ↦ I.mul_mem_left _ (hfI e he)

/-- On a set with constant fibre standard monomials, local reduced bases on basic charts
in the reduced closure have the same leading exponents and give a parametric basis. -/
theorem isParametric_of_isReducedGroebnerBasis {S : Set (PrimeSpectrum A)}
    (hs : S ⊆ m.standardMonomialsStratum I E)
    (h : ∀ p ∈ S, ∃ c : BasicCondition A, c.equations = PrimeSpectrum.vanishingIdeal S ∧
      p ∈ c.carrier ∧ c.carrier ⊆ S ∧
        ∃ H, m.IsReducedGroebnerBasis H (I.map (map c.coefficientMap))) :
    m.IsParametric I S {e | Minimal (· ∉ E) e} := by
  refine isParametric_iff.2 fun p hp ↦ ?_
  obtain ⟨c, hc, hpc, hsub, H, hH⟩ := h p hp
  refine ⟨c, hc, hpc, hsub, H, hH, ?_⟩
  have hE := mem_standardMonomialsStratum.1 (hs hp)
  rw [BasicCondition.fiberIdeal_eq_map_toResidueField hpc,
    hH.isGroebnerBasis.standardMonomials_map _ (fun g hg _ ↦ (hH.monic g hg).isUnit_leadingCoeff)]
    at hE
  rw [hH.image_degree_eq_minimal, hE]

/-- Chart numerators on a relatively open cover of a set with constant fibre standard
monomials give a parametric basis indexed by the minimal nonstandard monomials. -/
theorem isParametric_of_isChartNumerators {S : Set (PrimeSpectrum A)}
    (hs : S ⊆ m.standardMonomialsStratum I E)
    (h : ∀ p ∈ S, ∃ c : BasicCondition A, c.equations = PrimeSpectrum.vanishingIdeal S ∧
      p ∈ c.carrier ∧ c.carrier ⊆ S ∧ ∃ G : Set (MvPolynomial σ A), c.IsChartNumerators m I G) :
    m.IsParametric I S {e | Minimal (· ∉ E) e} := by
  refine isParametric_of_isReducedGroebnerBasis hs fun p hp ↦ ?_
  obtain ⟨c, hc, hpc, hsub, G, hG⟩ := h p hp
  obtain ⟨H, hH, -⟩ := BasicCondition.isChartNumerators_iff.1 hG
  exact ⟨c, hc, hpc, hsub, H, hH⟩

/-- For a homogeneous ideal in finitely many variables, each standard monomial stratum is
parametric, with leading exponents the minimal elements of the complement of the standard
monomials. -/
theorem isParametric_standardMonomialsStratum [Finite σ]
    (hI : I.IsHomogeneous (homogeneousSubmodule σ A)) :
    m.IsParametric I (m.standardMonomialsStratum I E) {e | Minimal (· ∉ E) e} := by
  refine isParametric_of_isChartNumerators (Set.Subset.refl _) fun p hp ↦ ?_
  obtain ⟨c, hc, hpc, hsub, G, -, hG⟩ := exists_isChartNumerators_standardMonomialsStratum hI hp
  exact ⟨c, hc, hpc, hsub, G, hG⟩

/-- **The strata of a homogeneous ideal are locally closed.** For a homogeneous ideal of `A[σ]`,
with `σ` finite, the primes at which the fibre ideal has a given set of standard monomials, or
equivalently of leading exponents, form a locally closed subset of `Spec A`. -/
theorem isLocallyClosed_standardMonomialsStratum [Finite σ]
    (hI : I.IsHomogeneous (homogeneousSubmodule σ A)) :
    IsLocallyClosed (m.standardMonomialsStratum I E) :=
  (isParametric_standardMonomialsStratum hI).isLocallyClosed

end MonomialOrder
