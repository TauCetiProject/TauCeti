/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors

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

* `MvPolynomial.mem_factorizationType_iff`: the entries of the type of `p ≠ 0` are the pairs
  (total degree, multiplicity in `p`) of the irreducible factors of `p`.
* `MvPolynomial.factorizationType_of_isUnit`, `Associated.factorizationType_eq`: units have the
  empty factorization type, and associated polynomials have the same one.
* `MvPolynomial.factorizationType_C_mul_of_isUnit` and, over a field,
  `MvPolynomial.factorizationType_C_mul`: a unit (nonzero) constant factor does not change the
  factorization type.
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

namespace MvPolynomial

variable {σ τ R S : Type*}

/-! ### Degrees and multiplicities of classes of associates -/

section Profile

variable [CommSemiring R] [NoZeroDivisors R] [CommSemiring S] [NoZeroDivisors S]

open scoped Classical in
/-- The pairs (degree, number of occurrences) of the distinct classes in a multiset of classes
of associated polynomials. -/
private noncomputable def profile (s : Multiset (Associates (MvPolynomial σ R))) :
    Multiset (ℕ × ℕ) :=
  s.dedup.map fun a ↦ (a.totalDegree, s.count a)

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
    (hn : n ≠ 0) : profile (n • {a}) = {(a.totalDegree, n)} := by
  classical
  simp [profile, Multiset.dedup_nsmul hn, Multiset.count_nsmul]

private theorem profile_map {e : Associates (MvPolynomial σ R) → Associates (MvPolynomial τ S)}
    (he : Function.Injective e) (hdeg : ∀ a, (e a).totalDegree = a.totalDegree)
    (s : Multiset (Associates (MvPolynomial σ R))) : profile (s.map e) = profile s := by
  classical
  simp only [profile, Multiset.dedup_map_of_injective he, Multiset.map_map, Function.comp_def,
    Multiset.count_map_eq_count' e s he, hdeg]

private theorem sum_map_mul_profile (s : Multiset (Associates (MvPolynomial σ R))) :
    ((profile s).map fun x ↦ x.1 * x.2).sum = (s.map Associates.totalDegree).sum := by
  classical
  rw [Finset.sum_multiset_map_count s Associates.totalDegree, profile, Multiset.map_map,
    Finset.sum_eq_multiset_sum, Multiset.toFinset_val]
  simp only [Function.comp_def, smul_eq_mul, mul_comm]

open scoped Classical in
private theorem exists_of_mem_profile {s : Multiset (Associates (MvPolynomial σ R))}
    {x : ℕ × ℕ} (hx : x ∈ profile s) :
    ∃ a ∈ s, x = (a.totalDegree, s.count a) := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨a, Multiset.mem_dedup.mp ha, rfl⟩

end Profile

/-! ### The factorization type -/

variable [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]

/-- The **factorization type** of a multivariate polynomial `p`: the multiset of pairs
`(totalDegree q, e)`, one for each class of associated irreducible factors `q` of `p`, where `e`
is the multiplicity of `q` in `p`. Units and the zero polynomial have the empty type. -/
noncomputable def factorizationType (p : MvPolynomial σ R) : Multiset (ℕ × ℕ) :=
  profile (normalizedFactors (Associates.mk p))

/-- The factorization type in terms of the normalized factors of the class of `p` up to
associates: the pairs of the degree and the number of occurrences of each distinct factor. -/
theorem factorizationType_def [DecidableEq (Associates (MvPolynomial σ R))]
    (p : MvPolynomial σ R) :
    factorizationType p = (normalizedFactors (Associates.mk p)).dedup.map
      fun a ↦ (a.totalDegree, (normalizedFactors (Associates.mk p)).count a) := by
  rw [factorizationType, profile]
  congr!

/-- The entries of the factorization type of a nonzero polynomial `p` are the pairs of the total
degree and the multiplicity in `p` of an irreducible factor of `p`. -/
theorem mem_factorizationType_iff {p : MvPolynomial σ R} (hp : p ≠ 0) {x : ℕ × ℕ} :
    x ∈ factorizationType p ↔
      ∃ q, Irreducible q ∧ q ∣ p ∧ (q.totalDegree, multiplicity q p) = x := by
  classical
  have hp' : Associates.mk p ≠ 0 := Associates.mk_ne_zero.mpr hp
  have hcount {q : MvPolynomial σ R} (hq : Irreducible q) :
      (normalizedFactors (Associates.mk p)).count (Associates.mk q) = multiplicity q p := by
    rw [← multiplicity_eq_of_emultiplicity_eq emultiplicity_mk_eq_emultiplicity,
      multiplicity_eq_count_normalizedFactors (Associates.irreducible_mk.mpr hq), normalize_eq]
  simp only [factorizationType_def, Multiset.mem_map, Multiset.mem_dedup,
    mem_normalizedFactors_iff hp', Associates.mk_surjective.exists]
  refine exists_congr fun q ↦ ⟨fun ⟨⟨hq, hdvd⟩, hx⟩ ↦ ?_, fun ⟨hq, hdvd, hx⟩ ↦ ?_⟩
  · have hq' := Associates.irreducible_mk.mp hq.irreducible
    exact ⟨hq', Associates.mk_dvd_mk.mp hdvd, by rw [← hx, hcount hq', Associates.totalDegree_mk]⟩
  · exact ⟨⟨(Associates.irreducible_mk.mpr hq).prime, Associates.mk_dvd_mk.mpr hdvd⟩,
      by rw [hcount hq, Associates.totalDegree_mk, hx]⟩

/-- The zero polynomial has the empty factorization type. -/
@[simp]
theorem factorizationType_zero : factorizationType (0 : MvPolynomial σ R) = 0 := by
  simp [factorizationType, profile]

/-- A unit has the empty factorization type. -/
theorem factorizationType_of_isUnit {p : MvPolynomial σ R} (hp : IsUnit p) :
    factorizationType p = 0 := by
  simp [factorizationType, profile, normalizedFactors_of_isUnit (Associates.isUnit_mk.mpr hp)]

/-- The constant polynomial `1` has the empty factorization type. -/
@[simp]
theorem factorizationType_one : factorizationType (1 : MvPolynomial σ R) = 0 :=
  factorizationType_of_isUnit isUnit_one

/-- Associated polynomials have the same factorization type. -/
theorem _root_.Associated.factorizationType_eq {p q : MvPolynomial σ R} (h : Associated p q) :
    factorizationType p = factorizationType q := by
  rw [factorizationType, factorizationType, Associates.mk_eq_mk_iff_associated.mpr h]

/-- Multiplying by a unit constant does not change the factorization type. -/
theorem factorizationType_C_mul_of_isUnit {c : R} (hc : IsUnit c) (p : MvPolynomial σ R) :
    factorizationType (C c * p) = factorizationType p :=
  (associated_unit_mul_left _ _ (hc.map C)).factorizationType_eq

/-- The factorization type of a product of two relatively prime polynomials is the sum of their
factorization types. -/
theorem factorizationType_mul {p q : MvPolynomial σ R} (h : IsRelPrime p q) :
    factorizationType (p * q) = factorizationType p + factorizationType q := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [factorizationType_of_isUnit (isRelPrime_zero_left.mp h)]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [factorizationType_of_isUnit (isRelPrime_zero_right.mp h)]
  rw [factorizationType, factorizationType, factorizationType, ← Associates.mk_mul_mk,
    normalizedFactors_mul (Associates.mk_ne_zero.mpr hp) (Associates.mk_ne_zero.mpr hq),
    profile_add (disjoint_normalizedFactors (Associates.mk_isRelPrime_iff.mpr h))]

/-- A positive power `qⁿ` of an irreducible polynomial has the factorization type
`{(totalDegree q, n)}`. -/
theorem factorizationType_pow_of_irreducible {q : MvPolynomial σ R} (hq : Irreducible q)
    {n : ℕ} (hn : n ≠ 0) : factorizationType (q ^ n) = {(q.totalDegree, n)} := by
  rw [factorizationType, Associates.mk_pow, normalizedFactors_pow,
    normalizedFactors_irreducible (Associates.irreducible_mk.mpr hq), normalize_eq,
    profile_nsmul_singleton _ hn, Associates.totalDegree_mk]

/-- An irreducible polynomial `q` has the factorization type `{(totalDegree q, 1)}`. -/
theorem factorizationType_of_irreducible {q : MvPolynomial σ R} (hq : Irreducible q) :
    factorizationType q = {(q.totalDegree, 1)} := by
  simpa using factorizationType_pow_of_irreducible hq one_ne_zero

/-- A multiplicative equivalence that preserves total degrees preserves factorization types. -/
theorem factorizationType_map_mulEquiv (e : MvPolynomial σ R ≃* MvPolynomial τ S)
    (he : ∀ q, (e q).totalDegree = q.totalDegree) (p : MvPolynomial σ R) :
    factorizationType (e p) = factorizationType p := by
  rw [factorizationType, factorizationType, ← Associates.congr_mk,
    normalizedFactors_map_mulEquiv (fun x ↦ by rw [normalize_eq, normalize_eq]),
    profile_map (Associates.congr e).injective]
  refine Associates.mk_surjective.forall.mpr fun q ↦ ?_
  rw [Associates.congr_mk, Associates.totalDegree_mk, Associates.totalDegree_mk, he]

/-- The sum of `degree × multiplicity` over the factorization type of `p` is the total degree
of `p`. -/
@[simp]
theorem sum_map_mul_factorizationType (p : MvPolynomial σ R) :
    ((factorizationType p).map fun x ↦ x.1 * x.2).sum = p.totalDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨t, ht⟩ := Multiset.map_surjective_of_surjective Associates.mk_surjective
    (normalizedFactors (Associates.mk p))
  have h0 : 0 ∉ t := fun h ↦ zero_notMem_normalizedFactors (Associates.mk p)
    (ht ▸ Multiset.mem_map.mpr ⟨0, h, Associates.mk_zero⟩)
  have hprod : Associated t.prod p := by
    rw [← Associates.mk_eq_mk_iff_associated, ← Associates.prod_mk, ht,
      ← associated_iff_eq]
    exact prod_normalizedFactors (Associates.mk_ne_zero.mpr hp)
  rw [factorizationType, sum_map_mul_profile, ← ht, Multiset.map_map,
    ← hprod.totalDegree_eq, totalDegree_multiset_prod_of_ne_zero h0]
  simp only [Function.comp_def, Associates.totalDegree_mk]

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
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨q, hirr, -, rfl⟩ := (mem_factorizationType_iff hp).mp hx
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0] at hirr
  refine hirr.not_isUnit ((Ne.isUnit fun hc ↦ hirr.ne_zero ?_).map C)
  rw [hc, C_0]

/-- Over a field, multiplying by a nonzero constant does not change the factorization type. -/
theorem factorizationType_C_mul {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : factorizationType (C c * p) = factorizationType p :=
  factorizationType_C_mul_of_isUnit hc.isUnit p

end MvPolynomial
