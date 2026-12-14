/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The factorization type of a multivariate polynomial

Over a domain `R` with unique factorization, `MvPolynomial σ R` has unique factorization, so
every nonzero polynomial `p` is, up to a unit, a product `∏ qᵢ ^ eᵢ` of pairwise non-associated
irreducible polynomials `qᵢ`. Its *factorization type* `MvPolynomial.factorizationType p` is the
multiset of the pairs `(totalDegree qᵢ, eᵢ)`, one for each class of associated irreducible
factors.

For a binary form over a finite field `𝔽_p` the irreducible factors are themselves forms, whose
degrees are the degrees over `𝔽_p` of the fields of definition of the zeros on `ℙ¹`, so the
factorization type is the splitting symbol `(f₁^e₁ f₂^e₂ ⋯)` of Davenport and Heilbronn. The
factorization type is invariant under multiplicative equivalences that preserve total degree,
such as invertible linear changes of variables, which is what makes the splitting symbol of a
binary cubic form an invariant of its `GL₂`-orbit.

## Main definitions

* `MvPolynomial.factorizationType p`: the multiset of pairs (total degree, multiplicity) of the
  irreducible factors of `p`, counted up to associates.

## Main results

* `Associated.totalDegree_eq`: associated polynomials over a domain have the same total degree.
* `MvPolynomial.factorizationType_of_isUnit`, `Associated.factorizationType_eq`: units have the
  empty factorization type, and associated polynomials have the same one.
* `MvPolynomial.factorizationType_mul`: the type of a product of relatively prime polynomials is
  the sum of their types.
* `MvPolynomial.factorizationType_pow_of_irreducible`: `qⁿ` has the type `{(deg q, n)}` for `q`
  irreducible and `n ≠ 0`.
* `MvPolynomial.factorizationType_map_mulEquiv`: a multiplicative equivalence preserving total
  degree preserves the factorization type.
* `MvPolynomial.sum_map_mul_factorizationType`: `∑ degree × multiplicity` is the total degree.
* `MvPolynomial.pos_snd_of_mem_factorizationType` and, over a field,
  `MvPolynomial.pos_fst_of_mem_factorizationType`: multiplicities and degrees are positive.

## References

* H. Davenport and H. Heilbronn, *On the density of discriminants of cubic fields. II*,
  Proc. Roy. Soc. London Ser. A **322** (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. **193** (2013), 439–499, §4.
-/

public section

open UniqueFactorizationMonoid

/-! ### Total degree over a domain -/

/-- Associated multivariate polynomials over a domain have the same total degree: the units are
the nonzero constants. -/
theorem Associated.totalDegree_eq {σ R : Type*} [CommRing R] [IsDomain R]
    {p q : MvPolynomial σ R} (h : Associated p q) : p.totalDegree = q.totalDegree := by
  obtain ⟨u, rfl⟩ := h
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp u.ne_zero,
    (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2, add_zero]

/-- Over a domain, the total degree of a product of nonzero polynomials is the sum of their
total degrees. -/
theorem MvPolynomial.totalDegree_multiset_prod_of_ne_zero {σ R : Type*} [CommRing R] [IsDomain R]
    {s : Multiset (MvPolynomial σ R)} (hs : 0 ∉ s) :
    s.prod.totalDegree = (s.map totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    rw [Multiset.mem_cons, not_or] at hs
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      totalDegree_mul_of_isDomain (Ne.symm hs.1) (Multiset.prod_ne_zero hs.2), ih hs.2]

namespace MvPolynomial

/-! ### Irreducible factors as classes of associates -/

section AssocFactors

variable {α β : Type*} [CommMonoidWithZero α] [CommMonoidWithZero β]

/-- `Multiset.map_mk_eq_map_mk_of_rel`, stated with `Associates.mk`. -/
private theorem map_mk_eq_of_rel {s t : Multiset α} (h : Multiset.Rel Associated s t) :
    s.map Associates.mk = t.map Associates.mk :=
  Multiset.map_mk_eq_map_mk_of_rel h

variable [UniqueFactorizationMonoid α] [UniqueFactorizationMonoid β]

/-- The irreducible factors of `p`, as classes of associated elements. -/
private noncomputable def assocFactors (p : α) : Multiset (Associates α) :=
  (factors p).map Associates.mk

private theorem assocFactors_eq_of_associated {p q : α} (h : Associated p q) :
    assocFactors p = assocFactors q :=
  map_mk_eq_of_rel (factors_rel_of_associated h)

private theorem assocFactors_mul {p q : α} (hp : p ≠ 0) (hq : q ≠ 0) :
    assocFactors (p * q) = assocFactors p + assocFactors q := by
  rw [assocFactors, map_mk_eq_of_rel (factors_mul hp hq), Multiset.map_add]
  rfl

private theorem assocFactors_pow_of_irreducible {q : α} (hq : Irreducible q) (n : ℕ) :
    assocFactors (q ^ n) = n • {Associates.mk q} := by
  obtain ⟨b, hqb, hb⟩ := factors_eq_singleton_of_irreducible hq
  rw [assocFactors, map_mk_eq_of_rel (factors_pow n), Multiset.map_nsmul, hb,
    Multiset.map_singleton, Associates.mk_eq_mk_iff_associated.mpr hqb]

private theorem assocFactors_map_mulEquiv (e : α ≃* β) (p : α) :
    assocFactors (e p) = (assocFactors p).map (Associates.congr e) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [assocFactors]
  have hmap : (assocFactors p).map (Associates.congr e) =
      ((factors p).map e).map Associates.mk := by
    simp [assocFactors, Multiset.map_map, Function.comp_def]
  rw [hmap, assocFactors]
  refine map_mk_eq_of_rel (factors_unique irreducible_of_factor (fun x hx ↦ ?_) ?_)
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact (MulEquiv.irreducible_iff e).mpr (irreducible_of_factor y hy)
  · rw [← map_multiset_prod]
    exact (factors_prod (by simpa using hp)).trans ((factors_prod hp).map e).symm

private theorem disjoint_assocFactors {p q : α} (h : IsRelPrime p q) :
    Disjoint (assocFactors p) (assocFactors q) := by
  refine Multiset.disjoint_left.mpr fun {a} hap haq ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hap
  obtain ⟨r', hr', hrr'⟩ := Multiset.mem_map.mp haq
  have hdvd : r ∣ q :=
    (Associates.mk_eq_mk_iff_associated.mp hrr').symm.dvd.trans (dvd_of_mem_factors hr')
  exact (irreducible_of_factor r hr).not_isUnit (h (dvd_of_mem_factors hr) hdvd)

end AssocFactors

variable {σ τ R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

/-! ### Degrees and multiplicities of classes of associates -/

section Profile

/-- The total degree of a class of associated polynomials. -/
private noncomputable def assocTotalDegree : Associates (MvPolynomial σ R) → ℕ :=
  Quotient.lift totalDegree fun _ _ h ↦ h.totalDegree_eq

private theorem assocTotalDegree_mk (p : MvPolynomial σ R) :
    assocTotalDegree (Associates.mk p) = p.totalDegree :=
  (rfl)

open scoped Classical in
/-- The pairs (degree, number of occurrences) of the distinct classes in a multiset of classes
of associated polynomials. -/
private noncomputable def profile (s : Multiset (Associates (MvPolynomial σ R))) :
    Multiset (ℕ × ℕ) :=
  s.dedup.map fun a ↦ (assocTotalDegree a, s.count a)

private theorem profile_add {s t : Multiset (Associates (MvPolynomial σ R))}
    (h : Disjoint s t) : profile (s + t) = profile s + profile t := by
  classical
  rw [profile, profile, profile, Multiset.Disjoint.dedup_add h, Multiset.map_add]
  congr 1 <;> refine Multiset.map_congr rfl fun a ha ↦ ?_ <;> rw [Multiset.mem_dedup] at ha
  · rw [Multiset.count_add, Multiset.count_eq_zero.mpr (Multiset.disjoint_left.mp h ha),
      add_zero]
  · rw [Multiset.count_add, Multiset.count_eq_zero.mpr (Multiset.disjoint_right.mp h ha),
      zero_add]

private theorem profile_nsmul_singleton (a : Associates (MvPolynomial σ R)) {n : ℕ}
    (hn : n ≠ 0) : profile (n • {a}) = {(assocTotalDegree a, n)} := by
  classical
  have hdedup : (Multiset.replicate n a).dedup = {a} :=
    (Multiset.Nodup.ext (Multiset.nodup_dedup _) (Multiset.nodup_singleton a)).mpr fun b ↦ by
      simp [Multiset.mem_replicate, hn]
  simp [Multiset.nsmul_singleton, profile, hdedup]

private theorem profile_map {e : Associates (MvPolynomial σ R) → Associates (MvPolynomial τ S)}
    (he : Function.Injective e) (hdeg : ∀ a, assocTotalDegree (e a) = assocTotalDegree a)
    (s : Multiset (Associates (MvPolynomial σ R))) : profile (s.map e) = profile s := by
  classical
  simp only [profile, Multiset.dedup_map_of_injective he, Multiset.map_map, Function.comp_def,
    Multiset.count_map_eq_count' e s he, hdeg]

private theorem sum_map_mul_profile (s : Multiset (Associates (MvPolynomial σ R))) :
    ((profile s).map fun x ↦ x.1 * x.2).sum = (s.map assocTotalDegree).sum := by
  classical
  rw [Finset.sum_multiset_map_count s assocTotalDegree, profile, Multiset.map_map,
    Finset.sum_eq_multiset_sum, Multiset.toFinset_val]
  simp only [Function.comp_def, smul_eq_mul, mul_comm]

open scoped Classical in
private theorem exists_of_mem_profile {s : Multiset (Associates (MvPolynomial σ R))}
    {x : ℕ × ℕ} (hx : x ∈ profile s) :
    ∃ a ∈ s, x = (assocTotalDegree a, s.count a) := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨a, Multiset.mem_dedup.mp ha, rfl⟩

end Profile

/-! ### The factorization type -/

variable [UniqueFactorizationMonoid R] [UniqueFactorizationMonoid S]

/-- The **factorization type** of a multivariate polynomial `p`: the multiset of pairs
`(totalDegree q, e)`, one for each class of associated irreducible factors `q` of `p`, where `e`
is the multiplicity of `q` in `p`. Units and the zero polynomial have the empty type. -/
noncomputable def factorizationType (p : MvPolynomial σ R) : Multiset (ℕ × ℕ) :=
  profile (assocFactors p)

/-- The zero polynomial has the empty factorization type. -/
@[simp]
theorem factorizationType_zero : factorizationType (0 : MvPolynomial σ R) = 0 := by
  simp [factorizationType, assocFactors, profile]

/-- A unit has the empty factorization type. -/
theorem factorizationType_of_isUnit {p : MvPolynomial σ R} (hp : IsUnit p) :
    factorizationType p = 0 := by
  simp [factorizationType, assocFactors, profile, factors_of_isUnit hp]

/-- The constant polynomial `1` has the empty factorization type. -/
@[simp]
theorem factorizationType_one : factorizationType (1 : MvPolynomial σ R) = 0 :=
  factorizationType_of_isUnit isUnit_one

/-- Associated polynomials have the same factorization type. -/
theorem _root_.Associated.factorizationType_eq {p q : MvPolynomial σ R} (h : Associated p q) :
    factorizationType p = factorizationType q := by
  rw [factorizationType, factorizationType, assocFactors_eq_of_associated h]

/-- The factorization type of a product of two relatively prime polynomials is the sum of their
factorization types. -/
theorem factorizationType_mul {p q : MvPolynomial σ R} (h : IsRelPrime p q) :
    factorizationType (p * q) = factorizationType p + factorizationType q := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [factorizationType_of_isUnit (isRelPrime_zero_left.mp h)]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [factorizationType_of_isUnit (isRelPrime_zero_right.mp h)]
  rw [factorizationType, assocFactors_mul hp hq, profile_add (disjoint_assocFactors h)]
  rfl

/-- A positive power `qⁿ` of an irreducible polynomial has the factorization type
`{(totalDegree q, n)}`. -/
theorem factorizationType_pow_of_irreducible {q : MvPolynomial σ R} (hq : Irreducible q)
    {n : ℕ} (hn : n ≠ 0) : factorizationType (q ^ n) = {(q.totalDegree, n)} := by
  rw [factorizationType, assocFactors_pow_of_irreducible hq, profile_nsmul_singleton _ hn,
    assocTotalDegree_mk]

/-- An irreducible polynomial `q` has the factorization type `{(totalDegree q, 1)}`. -/
theorem factorizationType_of_irreducible {q : MvPolynomial σ R} (hq : Irreducible q) :
    factorizationType q = {(q.totalDegree, 1)} := by
  simpa using factorizationType_pow_of_irreducible hq one_ne_zero

/-- A multiplicative equivalence that preserves total degrees preserves factorization types. -/
theorem factorizationType_map_mulEquiv (e : MvPolynomial σ R ≃* MvPolynomial τ S)
    (he : ∀ q, (e q).totalDegree = q.totalDegree) (p : MvPolynomial σ R) :
    factorizationType (e p) = factorizationType p := by
  rw [factorizationType, factorizationType, assocFactors_map_mulEquiv,
    profile_map (Associates.congr e).injective]
  refine Associates.mk_surjective.forall.mpr fun q ↦ ?_
  rw [Associates.congr_mk, assocTotalDegree_mk, assocTotalDegree_mk, he]

/-- The sum of `degree × multiplicity` over the factorization type of `p` is the total degree
of `p`. -/
theorem sum_map_mul_factorizationType (p : MvPolynomial σ R) :
    ((factorizationType p).map fun x ↦ x.1 * x.2).sum = p.totalDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [factorizationType, sum_map_mul_profile, assocFactors, Multiset.map_map]
  simp only [Function.comp_def, assocTotalDegree_mk]
  rw [← (factors_prod hp).totalDegree_eq, totalDegree_multiset_prod_of_ne_zero]
  exact fun h ↦ (irreducible_of_factor _ h).ne_zero rfl

/-- Every multiplicity in a factorization type is positive. -/
theorem pos_snd_of_mem_factorizationType {p : MvPolynomial σ R} {x : ℕ × ℕ}
    (hx : x ∈ factorizationType p) : 0 < x.2 := by
  classical
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_profile hx
  exact Multiset.count_pos.mpr ha

/-- Over a field, every degree in a factorization type is positive: irreducible polynomials are
not constant. -/
theorem pos_fst_of_mem_factorizationType {K : Type*} [Field K] {p : MvPolynomial σ K}
    {x : ℕ × ℕ} (hx : x ∈ factorizationType p) : 0 < x.1 := by
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_profile hx
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp ha
  have hirr := irreducible_of_factor q hq
  rw [assocTotalDegree_mk, Nat.pos_iff_ne_zero]
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0] at hirr
  refine hirr.not_isUnit ((Ne.isUnit fun hc ↦ hirr.ne_zero ?_).map C)
  rw [hc, C_0]

end MvPolynomial
