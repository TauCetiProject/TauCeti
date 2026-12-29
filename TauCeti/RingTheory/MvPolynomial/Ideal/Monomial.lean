/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.Data.Finsupp.LexSegment
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.MvPolynomial.Division
import TauCeti.Algebra.MonoidAlgebra.Ideal
import TauCeti.Data.Finsupp.Diagram
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.Data.Finsupp.WellQuasiOrder
import TauCeti.Data.Finsupp.Multiset
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Monomial ideals and their Hilbert functions

An ideal `I` of `R[X_i : i ∈ σ]` is *monomial* (`Ideal.IsMonomial`) when it contains the monomial
`X ^ s` for every exponent `s` occurring in one of its elements. Such an ideal is determined by its
monomials: a polynomial lies in `I` exactly when all its monomials do, so `I` is spanned by the
monomials it contains, and two monomial ideals with the same monomials are equal. Monomial ideals
are homogeneous for every weighted grading. Conversely, Mathlib's
`MvPolynomial.mem_ideal_span_monomial_image` shows that an ideal spanned by monomials is monomial.

For a monomial ideal over a nontrivial ring, the standard monomials for any monomial order are the
exponents of the monomials outside `I`. Hence, over a field and in finitely many variables, the
Hilbert function counts monomials: writing `I.monomialsOfDegree d` for the exponents of degree `d`
of the monomials in `I`,

`H(I; d) + #(I.monomialsOfDegree d) = (card σ).multichoose d`,

the number of monomials of degree `d`. Every homogeneous ideal has the Hilbert function of a
monomial ideal, its ideal of leading terms for any monomial order; this is how questions about
Hilbert functions of homogeneous ideals reduce to counting monomials, as in Macaulay's theorem.
The exponents of degree `d + 1` in an ideal contain the upper shadow of those of degree `d`.

## Main definitions

* `Ideal.IsMonomial I`: every monomial occurring in an element of `I` lies in `I`.
* `Ideal.monomialsOfDegree I d`: the exponents of degree `d` of the monomials in `I`.

## Main results

* `Ideal.IsMonomial.mem_iff`, `Ideal.IsMonomial.le_iff`, `Ideal.IsMonomial.ext`,
  `Ideal.IsMonomial.eq_span`: a monomial ideal is determined by its monomials.
* `Ideal.isMonomial_span_monomial`: an ideal spanned by monomials is monomial.
* `Ideal.IsMonomial.mul`, `Ideal.IsMonomial.pow`: products and powers of monomial ideals are
  monomial.
* `Ideal.IsMonomial.monomial_mem_mul_iff`, `Ideal.IsMonomial.monomial_mem_pow_iff`: the monomials
  in products and powers of monomial ideals.
* `Ideal.IsMonomial.smul_mem_iff`: coefficients that are not zero divisors can be cancelled from
  membership in a monomial ideal.
* `Ideal.isLowerSet_setOf_monomial_notMem`: the monomials outside any ideal form a lower set.
* `Ideal.IsMonomial.exists_eq_span_degree_le`: in finitely many variables, monomials of bounded
  degree suffice to generate a monomial ideal.
* `Ideal.exists_lt_ge_of_isMonomial`: a sequence of monomial ideals in finitely many variables
  has a pair ordered by reverse inclusion.
* `Ideal.IsMonomial.isHomogeneous`: monomial ideals are homogeneous.
* `Ideal.IsMonomial.mem_standardMonomials_iff`: the standard monomials of a monomial ideal are
  the monomials outside it.
* `Ideal.monomialUpShadow_monomialsOfDegree_subset`: the monomials of an ideal are closed under
  upper shadows.
* `Ideal.eventually_monomialUpShadow_monomialsOfDegree_eq`: in large degrees each monomial in
  the ideal is a variable times a monomial in the ideal.
* `MonomialOrder.hilbertFunction_eq_ncard_standardMonomials`: the Hilbert function of a
  homogeneous ideal counts its standard monomials in each degree.
* `Ideal.IsMonomial.hilbertFunction_add_card_monomialsOfDegree`: the Hilbert function of a
  monomial ideal counts the monomials outside it.
* `MonomialOrder.isMonomial_span_leadingTerm`, `MonomialOrder.hilbertFunction_span_leadingTerm`:
  over a field, the ideal spanned by the leading terms of a set of polynomials is monomial, and the
  ideal of leading terms of a homogeneous ideal has the same Hilbert function as the ideal.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer UTM, 2015,
  Chapter 2, §4, Lemmas 2 and 3 (monomial ideals), and Chapter 9, §3, Proposition 9 (the Hilbert
  function of an ideal and of its ideal of leading terms).
* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), §2.
-/

public section

open MvPolynomial Finset

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- For any monomial order, the Hilbert function of a homogeneous ideal in degree `s`
counts its standard monomials of degree `s`. If there are infinitely many, both the
finrank and the natural cardinality are zero by convention. -/
theorem MonomialOrder.hilbertFunction_eq_ncard_standardMonomials {σ k : Type*} [Field k]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (s : ℕ) :
    I.hilbertFunction s = (m.standardMonomials I ∩ {c | c.degree = s}).ncard := by
  rw [Ideal.hilbertFunction_def, TauCeti.GradedAlgebra.quotientPiece_def,
    ← weightedHomogeneousSubmodule_one, m.finrank_map_weightedHomogeneousSubmodule
      (Ideal.isHomogeneous_weightedHomogeneousSubmodule_one_iff.mpr hI),
    Nat.card_coe_set_eq, Pi.one_def, ← Finsupp.degree_eq_weight_one]

namespace Ideal

section CommSemiring

variable {σ R : Type*} [CommSemiring R] {I J : Ideal (MvPolynomial σ R)}

/-- An ideal of `R[X_i : i ∈ σ]` is *monomial* if it contains the monomial `X ^ s` for every
exponent `s` in the support of each of its elements. Equivalently, it is spanned by monomials
(see `Ideal.isMonomial_span_monomial`). -/
def IsMonomial (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∀ p ∈ I, ∀ s ∈ p.support, monomial s 1 ∈ I

theorem isMonomial_iff :
    I.IsMonomial ↔ ∀ p ∈ I, ∀ s ∈ p.support, monomial s (1 : R) ∈ I :=
  Iff.rfl

theorem IsMonomial.monomial_mem (hI : I.IsMonomial) {p : MvPolynomial σ R} (hp : p ∈ I)
    {s : σ →₀ ℕ} (hs : s ∈ p.support) : monomial s 1 ∈ I :=
  hI p hp s hs

/-- A polynomial lies in a monomial ideal exactly when each of its monomials does. -/
theorem IsMonomial.mem_iff (hI : I.IsMonomial) {p : MvPolynomial σ R} :
    p ∈ I ↔ ∀ s ∈ p.support, monomial s 1 ∈ I := by
  refine ⟨fun hp _ hs ↦ hI.monomial_mem hp hs, fun h ↦ ?_⟩
  exact mem_submodule_of_support (N := I.restrictScalars R) h

/-- A monomial ideal lies in another ideal exactly when its monomials do. -/
theorem IsMonomial.le_iff (hI : I.IsMonomial) :
    I ≤ J ↔ ∀ s, monomial s (1 : R) ∈ I → monomial s 1 ∈ J := by
  refine ⟨fun h _ hs ↦ h hs, fun h p hp ↦ ?_⟩
  exact mem_submodule_of_support (N := J.restrictScalars R) fun s hs ↦ h s (hI.monomial_mem hp hs)

/-- Two monomial ideals containing the same monomials are equal. -/
theorem IsMonomial.ext (hI : I.IsMonomial) (hJ : J.IsMonomial)
    (h : ∀ s, monomial s (1 : R) ∈ I ↔ monomial s 1 ∈ J) : I = J :=
  le_antisymm (hI.le_iff.2 fun s ↦ (h s).1) (hJ.le_iff.2 fun s ↦ (h s).2)

/-- A monomial ideal is spanned by the monomials it contains. -/
theorem IsMonomial.eq_span (hI : I.IsMonomial) :
    I = span ((fun s ↦ monomial s (1 : R)) '' {s | monomial s 1 ∈ I}) := by
  refine le_antisymm (hI.le_iff.2 fun s hs ↦ subset_span ⟨s, hs, rfl⟩) ?_
  rw [span_le]
  rintro _ ⟨s, hs, rfl⟩
  exact hs

/-- An ideal spanned by monomials is monomial. -/
theorem isMonomial_span_monomial (S : Set (σ →₀ ℕ)) :
    (span ((fun s ↦ monomial s (1 : R)) '' S)).IsMonomial := by
  intro p hp s hs
  rw [mem_ideal_span_monomial_image] at hp ⊢
  intro t ht
  rw [Finset.mem_singleton.1 (support_monomial_subset ht)]
  exact hp s hs

@[simp]
theorem isMonomial_bot : (⊥ : Ideal (MvPolynomial σ R)).IsMonomial := by
  simpa using isMonomial_span_monomial (R := R) (∅ : Set (σ →₀ ℕ))

@[simp]
theorem isMonomial_top : (⊤ : Ideal (MvPolynomial σ R)).IsMonomial :=
  isMonomial_iff.mpr fun _ _ _ _ ↦ Submodule.mem_top

/-- An ideal spanned by variables is monomial. -/
theorem isMonomial_span_X_image (s : Set σ) :
    (span (X '' s) : Ideal (MvPolynomial σ R)).IsMonomial := by
  have h := isMonomial_span_monomial (R := R) ((fun i ↦ Finsupp.single i 1) '' s)
  rwa [Set.image_image] at h

/-- The product of two monomial ideals is monomial. -/
theorem IsMonomial.mul (hI : I.IsMonomial) (hJ : J.IsMonomial) : (I * J).IsMonomial := by
  -- `I * J` is spanned by the monomials whose exponent is a sum of exponents from `I` and `J`
  have h : I * J = span ((fun s ↦ monomial s (1 : R)) ''
      {s | ∃ a, monomial a 1 ∈ I ∧ ∃ b, monomial b 1 ∈ J ∧ a + b = s}) := by
    conv_lhs => rw [hI.eq_span, hJ.eq_span, span_mul_span]
    congr 1
    ext p
    simp [Set.mem_mul, monomial_mul_monomial]
  exact h ▸ isMonomial_span_monomial _

/-- The powers of a monomial ideal are monomial. -/
theorem IsMonomial.pow (hI : I.IsMonomial) (n : ℕ) : (I ^ n).IsMonomial := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hI

/-- A monomial lies in the product of two monomial ideals exactly when it is divisible by the
product of a monomial of each. -/
theorem IsMonomial.monomial_mem_mul_iff (hI : I.IsMonomial) (hJ : J.IsMonomial) {s : σ →₀ ℕ} :
    monomial s (1 : R) ∈ I * J ↔
      ∃ a, monomial a (1 : R) ∈ I ∧ ∃ b, monomial b (1 : R) ∈ J ∧ a + b ≤ s := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, b, hb, hab⟩ ↦ ?_⟩
  · cases subsingleton_or_nontrivial R
    · exact ⟨0, by simp [Subsingleton.elim (1 : R) 0], 0, by simp [Subsingleton.elim (1 : R) 0],
        by simp⟩
    have hmul := AddMonoidAlgebra.ideal_span_of'_image_add (R := R)
      {a : σ →₀ ℕ | monomial a (1 : R) ∈ I} {b | monomial b (1 : R) ∈ J}
    rw [hI.eq_span, hJ.eq_span] at h
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ :=
      mem_ideal_span_monomial_image.1 (hmul.ge h) s
        (by classical simp [mem_support_iff, coeff_monomial])
    exact ⟨a, ha, b, hb, hab⟩
  · refine (I * J).mem_of_dvd (monomial_dvd_monomial.2 ⟨Or.inr hab, dvd_rfl⟩) ?_
    rw [← mul_one (1 : R), ← monomial_mul_monomial]
    exact Ideal.mul_mem_mul ha hb

/-- A monomial `X ^ s` lies in the `n`-th power of a monomial ideal exactly when `s` dominates a sum
of `n` exponents, with repetitions allowed, of monomials of the ideal. -/
theorem IsMonomial.monomial_mem_pow_iff (hI : I.IsMonomial) {n : ℕ} {s : σ →₀ ℕ} :
    monomial s (1 : R) ∈ I ^ n ↔
      ∃ t : Multiset (σ →₀ ℕ), (∀ a ∈ t, monomial a (1 : R) ∈ I) ∧ t.card = n ∧ t.sum ≤ s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', hI.monomial_mem_mul_iff (hI.pow n)]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      obtain ⟨t, ht, hcard, hsum⟩ := ih.1 hb
      exact ⟨a ::ₘ t, by simpa using ⟨ha, ht⟩, by simp [hcard],
        by simpa using (add_le_add_right hsum a).trans hab⟩
    · rintro ⟨t, ht, hcard, hsum⟩
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (n.succ_pos.trans_eq hcard.symm)
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
      simp only [Multiset.mem_cons, forall_eq_or_imp, Multiset.card_cons,
        Nat.add_right_cancel_iff, Multiset.sum_cons] at ht hcard hsum
      exact ⟨a, ht.1, t.sum, ih.2 ⟨t, ht.2, hcard, le_rfl⟩, hsum⟩

/-- A coefficient that is not a zero divisor can be cancelled from membership in a monomial
ideal. -/
theorem IsMonomial.smul_mem_iff (hI : I.IsMonomial) {c : R} (hc : IsSMulRegular R c)
    {p : MvPolynomial σ R} : c • p ∈ I ↔ p ∈ I := by
  have hsupp : (c • p).support = p.support := by
    ext s
    simp only [mem_support_iff, AddMonoidAlgebra.coeff_smul, smul_apply]
    exact not_congr ⟨fun h ↦ hc (h.trans (smul_zero c).symm), fun h ↦ by rw [h, smul_zero]⟩
  rw [hI.mem_iff, hI.mem_iff, hsupp]

/-- A monomial ideal is homogeneous for the grading by every weight. -/
theorem IsMonomial.isHomogeneous_weightedHomogeneousSubmodule {M : Type*} [AddCommMonoid M]
    [DecidableEq M] (w : σ → M) (hI : I.IsMonomial) :
    I.IsHomogeneous (weightedHomogeneousSubmodule R w) := by
  rw [hI.eq_span]
  refine homogeneous_span _ _ ?_
  rintro _ ⟨s, -, rfl⟩
  exact ⟨_, isWeightedHomogeneous_monomial w s 1 rfl⟩

/-- A monomial ideal is homogeneous for the grading by total degree. -/
theorem IsMonomial.isHomogeneous (hI : I.IsMonomial) :
    I.IsHomogeneous (homogeneousSubmodule σ R) :=
  isHomogeneous_weightedHomogeneousSubmodule_one_iff.1
    (hI.isHomogeneous_weightedHomogeneousSubmodule 1)

/-- For any monomial order, the standard monomials of a monomial ideal over a nontrivial ring are
the exponents of the monomials outside it. -/
theorem IsMonomial.mem_standardMonomials_iff [Nontrivial R] (m : MonomialOrder σ)
    (hI : I.IsMonomial) {c : σ →₀ ℕ} :
    c ∈ m.standardMonomials I ↔ monomial c (1 : R) ∉ I := by
  classical
  rw [MonomialOrder.mem_standardMonomials_iff]
  refine ⟨fun hc hcI ↦ ?_, fun hc p hp hp0 hpc ↦ hc ?_⟩
  · refine hc _ hcI ((monomial_eq_zero).not.2 one_ne_zero) ?_
    simp [m.degree_monomial]
  · rw [← tsub_add_cancel_of_le hpc, ← mul_one (1 : R), ← monomial_mul_monomial]
    exact I.mul_mem_left _ (hI p hp _ (m.degree_mem_support hp0))

/-- The exponents of the monomials outside an ideal form a lower set for divisibility. -/
theorem isLowerSet_setOf_monomial_notMem (I : Ideal (MvPolynomial σ R)) :
    IsLowerSet {u : σ →₀ ℕ | monomial u (1 : R) ∉ I} := by
  intro u v hvu hu hv
  apply hu
  exact I.mem_of_dvd (monomial_dvd_monomial.2 ⟨Or.inr hvu, dvd_rfl⟩) hv

/-- An infinite sequence of monomial ideals in finitely many variables contains a pair ordered
by reverse inclusion. -/
theorem exists_lt_ge_of_isMonomial [Finite σ] (J : ℕ → Ideal (MvPolynomial σ R))
    (hJ : ∀ n, (J n).IsMonomial) : ∃ m n : ℕ, m < n ∧ J n ≤ J m := by
  let s (n : ℕ) : LowerSet (σ →₀ ℕ) := ⟨_, isLowerSet_setOf_monomial_notMem (J n)⟩
  obtain ⟨m, n, hmn, hsub⟩ := wellQuasiOrdered_le s
  exact ⟨m, n, hmn, (hJ n).le_iff.2 fun u hu ↦ by
    by_contra hnot
    exact hsub hnot hu⟩

/-- In finitely many variables, a monomial ideal is generated by its monomials of bounded
total degree. -/
theorem IsMonomial.exists_eq_span_degree_le [Finite σ] (hI : I.IsMonomial) :
    ∃ N : ℕ, I = span ((fun u ↦ monomial u (1 : R)) ''
      {u | monomial u 1 ∈ I ∧ u.degree ≤ N}) := by
  classical
  let D := {u : σ →₀ ℕ | monomial u (1 : R) ∈ I}
  let N := D.diagramVertices.sup Finsupp.degree
  refine ⟨N, le_antisymm (fun p hp ↦ mem_ideal_span_monomial_image.2 fun u hu ↦ ?_)
    (span_le.2 ?_)⟩
  · obtain ⟨v, hv, hvu⟩ := Set.exists_mem_diagramVertices_le (D := D) (hI.monomial_mem hp hu)
    exact ⟨v, ⟨D.diagramVertices_subset hv, Finset.le_sup (f := Finsupp.degree) hv⟩, hvu⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hu.1

variable [Fintype σ]

/-- The exponents of degree `d` of the monomials in `I`. -/
noncomputable def monomialsOfDegree (I : Ideal (MvPolynomial σ R)) (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  open Classical in {u ∈ univ.finsuppAntidiag d | monomial u 1 ∈ I}

@[simp]
theorem mem_monomialsOfDegree {d : ℕ} {u : σ →₀ ℕ} :
    u ∈ I.monomialsOfDegree d ↔ u.degree = d ∧ monomial u 1 ∈ I := by
  classical
  simp [monomialsOfDegree, mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem monomialsOfDegree_subset_finsuppAntidiag [DecidableEq σ] (I : Ideal (MvPolynomial σ R))
    (d : ℕ) : I.monomialsOfDegree d ⊆ univ.finsuppAntidiag d := fun u hu ↦ by
  simpa [mem_finsuppAntidiag, Finsupp.degree_eq_sum] using (mem_monomialsOfDegree.1 hu).1

theorem monomialsOfDegree_mono {d : ℕ} (h : I ≤ J) :
    I.monomialsOfDegree d ⊆ J.monomialsOfDegree d := fun _ hu ↦ by
  rw [mem_monomialsOfDegree] at hu ⊢
  exact ⟨hu.1, h hu.2⟩

/-- The monomials of an ideal are closed under multiplication by the variables: the upper shadow
of the exponents of degree `d` consists of exponents of degree `d + 1` in the ideal. -/
theorem monomialUpShadow_monomialsOfDegree_subset [DecidableEq σ] (I : Ideal (MvPolynomial σ R))
    (d : ℕ) : (I.monomialsOfDegree d).monomialUpShadow ⊆ I.monomialsOfDegree (d + 1) := by
  intro v hv
  obtain ⟨u, hu, i, rfl⟩ := mem_monomialUpShadow.1 hv
  rw [mem_monomialsOfDegree] at hu ⊢
  refine ⟨by simp [hu.1], ?_⟩
  rw [← mul_one (1 : R), ← monomial_mul_monomial]
  exact I.mul_mem_right _ hu.2

open Filter in
/-- In sufficiently large degrees, the monomials in an ideal are exactly the products of
variables with monomials of the preceding degree in the ideal. This holds for every ideal,
since Dickson's lemma bounds the degrees of its minimal monomials. -/
theorem eventually_monomialUpShadow_monomialsOfDegree_eq [DecidableEq σ]
    (I : Ideal (MvPolynomial σ R)) :
    ∀ᶠ d in atTop, (I.monomialsOfDegree d).monomialUpShadow = I.monomialsOfDegree (d + 1) := by
  let D : Set (σ →₀ ℕ) := {u | monomial u 1 ∈ I}
  filter_upwards [eventually_ge_atTop (D.diagramVertices.sup Finsupp.degree)] with d hd
  refine (I.monomialUpShadow_monomialsOfDegree_subset d).antisymm fun v hv ↦ ?_
  obtain ⟨hdeg, hvI⟩ := mem_monomialsOfDegree.mp hv
  obtain ⟨u, hu, huv⟩ := Set.exists_mem_diagramVertices_le (D := D) hvI
  have hud : u.degree ≤ d := (Finset.le_sup (f := Finsupp.degree) hu).trans hd
  -- The quotient by the minimal monomial has a variable to spare.
  obtain ⟨w, rfl⟩ := le_iff_exists_add.mp huv
  induction w using Finsupp.induction_add_single_one with
  | zero =>
    rw [add_zero] at hdeg
    omega
  | add_single_one i t _ =>
    rw [← add_assoc] at hdeg ⊢
    refine add_single_mem_monomialUpShadow (mem_monomialsOfDegree.mpr ⟨?_, ?_⟩) i
    · simpa only [map_add, Finsupp.degree_single, Nat.add_right_cancel_iff] using hdeg
    · rw [← mul_one (1 : R), ← monomial_mul_monomial]
      exact I.mul_mem_right _ (D.diagramVertices_subset hu)

end CommSemiring

section Field

universe u

variable {σ : Type u} {k : Type*} [Field k] {I : Ideal (MvPolynomial σ k)}

/-- The Hilbert function of a monomial ideal counts the monomials outside it: in each degree `d`,
`H(I; d)` and the number of monomials of degree `d` in `I` add up to the number of all monomials
of degree `d`. -/
theorem IsMonomial.hilbertFunction_add_card_monomialsOfDegree [Fintype σ] (hI : I.IsMonomial)
    (d : ℕ) :
    I.hilbertFunction d + #(I.monomialsOfDegree d) = (Fintype.card σ).multichoose d := by
  classical
  obtain ⟨m⟩ : Nonempty (MonomialOrder.{u, u} σ) := MonomialOrder.nonempty_of_small
  have hstd : m.standardMonomials I ∩ {c | c.degree = d} =
      ↑(univ.finsuppAntidiag d \ I.monomialsOfDegree d) := by
    ext c
    rw [Set.mem_inter_iff, hI.mem_standardMonomials_iff]
    simp only [Set.mem_ofPred_eq, coe_sdiff,
      Set.mem_sdiff, mem_coe, mem_monomialsOfDegree, mem_finsuppAntidiag, subset_univ, and_true]
    rw [← Finsupp.degree_eq_sum]
    tauto
  have hH : I.hilbertFunction d = #(univ.finsuppAntidiag d \ I.monomialsOfDegree d) := by
    rw [m.hilbertFunction_eq_ncard_standardMonomials hI.isHomogeneous,
      hstd, Set.ncard_coe_finset]
  calc I.hilbertFunction d + #(I.monomialsOfDegree d)
      = #(univ.finsuppAntidiag d) := by
        rw [hH, card_sdiff_add_card_eq_card (monomialsOfDegree_subset_finsuppAntidiag I d)]
    _ = (Fintype.card σ).multichoose d := by
        rw [card_finsuppAntidiag_nat_eq_multichoose, card_univ]

/-- The Hilbert function of a monomial ideal in degree `d` is the number of monomials of degree `d`
outside it. -/
theorem IsMonomial.hilbertFunction_eq [Fintype σ] (hI : I.IsMonomial) (d : ℕ) :
    I.hilbertFunction d = (Fintype.card σ).multichoose d - #(I.monomialsOfDegree d) := by
  rw [← hI.hilbertFunction_add_card_monomialsOfDegree d, Nat.add_sub_cancel]

end Field

end Ideal

namespace MonomialOrder

variable {σ k : Type*} [Field k]

/-- Over a field, the ideal spanned by the leading terms of any set of polynomials, for any
monomial order, is monomial. In particular the ideal of leading terms of an ideal is monomial. -/
theorem isMonomial_span_leadingTerm (m : MonomialOrder σ) (B : Set (MvPolynomial σ k)) :
    (Ideal.span (m.leadingTerm '' B)).IsMonomial := by
  rw [m.span_leadingTerm_eq_span_monomial', ← Set.image_image (fun s ↦ monomial s (1 : k))]
  exact Ideal.isMonomial_span_monomial _

/-- A homogeneous ideal and its ideal of leading terms, for any monomial order, have the same
Hilbert function. -/
theorem hilbertFunction_span_leadingTerm (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (d : ℕ) :
    (Ideal.span (m.leadingTerm '' (I : Set (MvPolynomial σ k)))).hilbertFunction d =
      I.hilbertFunction d := by
  rw [Ideal.hilbertFunction_def, Ideal.hilbertFunction_def,
    TauCeti.GradedAlgebra.quotientPiece_def, TauCeti.GradedAlgebra.quotientPiece_def,
    ← weightedHomogeneousSubmodule_one]
  exact finrank_map_weightedHomogeneousSubmodule_span_leadingTerm
    (Ideal.isHomogeneous_weightedHomogeneousSubmodule_one_iff.2 hI) d

end MonomialOrder
