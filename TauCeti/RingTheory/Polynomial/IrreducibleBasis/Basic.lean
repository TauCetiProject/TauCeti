/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.SquarefreeBasis

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Squarefree.Basic
import TauCeti.Algebra.GCDMonoid.Basic
import TauCeti.Algebra.Polynomial.Irreducible
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Irreducible bases of finite families of polynomials

Let `D` be a GCD domain and `F` a finite family of polynomials in one
distinguished variable over `D`. An *irreducible basis* of `F` is a finite set `B` of pairwise
nonassociated irreducible polynomials of positive degree such that every member of `F` is a
constant times a product of powers of members of `B`, and every member of `B` divides some
nonzero member of `F`. The constant is the content of the member up to a unit; the product of
powers is primitive. Zero members are reconstructed with the constant `0` and
contribute nothing to the basis.

The intended coefficient ring is `D = MvPolynomial (Fin n) R` over a field `R`, which is a
unique factorization domain by Mathlib's `MvPolynomial.uniqueFactorizationMonoid`. Projection
operators for cylindrical algebraic decomposition (McCallum's and Lazard's) are applied to an
irreducible basis of the input family together with the contents, and the signs and roots of
the original family are recovered from those of the basis and the contents. By Gauss's lemma
the basis stays irreducible over the fraction field of `D`. An irreducible basis is in
particular a squarefree basis (`Finset.IsSquarefreeBasis`), so its members are pairwise coprime
and its product is squarefree over the fraction field; hence resultants of distinct members are
nonzero, and in characteristic zero (as for `R = ℝ`) so are discriminants of members. In
positive characteristic an irreducible member can be inseparable, with zero discriminant.

## Main definitions and results

* `Finset.IsIrreducibleBasis F B`: `B` is an irreducible basis of the finite family `F`.
* `Finset.exists_isIrreducibleBasis`: every finite family has an irreducible basis. It rests on
  `Polynomial.exists_eq_C_mul_prod_irreducible`: every polynomial is a constant times a
  product of irreducible polynomials of positive degree.
* `Polynomial.exists_C_mul_eq_C_mul_prod_irreducible_map`: over any domain, a nonzero constant
  multiple of a polynomial is a constant times a product of polynomials over the domain that are
  irreducible over its fraction field.
* `Finset.IsIrreducibleBasis.isPrimitive`: the members of the basis are primitive.
* `Finset.IsIrreducibleBasis.isSquarefreeBasis`: an irreducible basis is a squarefree basis.
  Content reconstruction, root recovery, the squarefreeness of products, and the nonvanishing of
  resultants and discriminants are proved for squarefree bases.
* `Finset.IsIrreducibleBasis.exists_associated_iff`: an irreducible polynomial of positive
  degree is associated to a member of the basis exactly when it divides a nonzero member of
  the family. Consequently any two irreducible bases agree up to associates
  (`Finset.IsIrreducibleBasis.exists_associated`, `Finset.IsIrreducibleBasis.exists_eq_C_mul`)
  and have the same cardinality (`Finset.IsIrreducibleBasis.card_eq`).
* `Finset.IsIrreducibleBasis.irreducible_map`: over the fraction field of `D`, the members of
  the basis are irreducible.
* `Finset.IsIrreducibleBasis.exists_associated_discr`,
  `Finset.IsIrreducibleBasis.exists_associated_resultant`: the discriminants and pairwise
  resultants of one irreducible basis are associated to those of any other.

## References

* S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*, in
  *Quantifier Elimination and Cylindrical Algebraic Decomposition*, Springer (1998), 242–268.
* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, Journal of Symbolic Computation 92 (2019), 52–69.
-/

public section

open Polynomial

namespace Finset

section Defs

variable {D : Type*} [CommRing D]

/-- `B` is an irreducible basis of the finite family `F` of polynomials over `D`: its members
are pairwise nonassociated irreducible polynomials of positive degree, every member of `F` is a
constant times a product of powers of members of `B`, and every member of `B` divides a nonzero
member of `F`. -/
structure IsIrreducibleBasis (F B : Finset D[X]) : Prop where
  /-- Every member of the basis is irreducible. -/
  irreducible : ∀ b ∈ B, Irreducible b
  /-- Every member of the basis has positive degree. -/
  natDegree_pos : ∀ b ∈ B, 0 < b.natDegree
  /-- Distinct members of the basis are not associated. -/
  eq_of_associated : ∀ b ∈ B, ∀ b' ∈ B, Associated b b' → b = b'
  /-- Every member of the family is a constant times a product of powers of the basis. -/
  exists_eq_C_mul_prod : ∀ f ∈ F, ∃ (c : D) (e : D[X] → ℕ), f = C c * ∏ b ∈ B, b ^ e b
  /-- Every member of the basis divides a nonzero member of the family. -/
  exists_dvd : ∀ b ∈ B, ∃ f ∈ F, f ≠ 0 ∧ b ∣ f

end Defs

variable {D : Type*} [CommRing D] {F B B' : Finset D[X]} {b b' : D[X]}

namespace IsIrreducibleBasis

section NoZeroDivisors

variable [NoZeroDivisors D]

/-- The members of an irreducible basis are primitive. -/
theorem isPrimitive (hB : F.IsIrreducibleBasis B) (hb : b ∈ B) : b.IsPrimitive :=
  (hB.irreducible b hb).isPrimitive (hB.natDegree_pos b hb).ne'

/-- An irreducible basis is a squarefree basis. -/
theorem isSquarefreeBasis (hB : F.IsIrreducibleBasis B) : F.IsSquarefreeBasis B where
  isPrimitive _ hb := hB.isPrimitive hb
  natDegree_pos := hB.natDegree_pos
  squarefree b hb := (hB.irreducible b hb).squarefree
  isRelPrime b hb b' hb' hne := (hB.irreducible b hb).isRelPrime_iff_not_dvd.2 fun h ↦ hne <|
    hB.eq_of_associated b hb b' hb' <|
      (hB.irreducible b hb).associated_of_dvd (hB.irreducible b' hb') h
  exists_eq_C_mul_prod := hB.exists_eq_C_mul_prod

end NoZeroDivisors

variable [IsGCDMonoid D]

/-- An irreducible polynomial of positive degree is associated to a member of an irreducible
basis of `F` exactly when it divides a nonzero member of `F`. -/
theorem exists_associated_iff (hB : F.IsIrreducibleBasis B) {q : D[X]} (hq : Irreducible q)
    (hdeg : 0 < q.natDegree) : (∃ b ∈ B, Associated q b) ↔ ∃ f ∈ F, f ≠ 0 ∧ q ∣ f := by
  have := hq.nontrivial_coeff
  have : IsDomain D := TauCeti.isDomain_of_isGCDMonoid
  refine ⟨fun ⟨b, hb, hqb⟩ ↦ ?_, fun ⟨f, hf, hf0, hqf⟩ ↦ ?_⟩
  · obtain ⟨f, hf, hf0, hbf⟩ := hB.exists_dvd b hb
    exact ⟨f, hf, hf0, hqb.dvd.trans hbf⟩
  obtain ⟨c, e, rfl⟩ := hB.exists_eq_C_mul_prod f hf
  have hc : c ≠ 0 := by rintro rfl; simp at hf0
  have hq' := hq.prime
  rcases hq'.dvd_or_dvd hqf with h | h
  · have := natDegree_le_of_dvd h (C_ne_zero.2 hc)
    rw [natDegree_C] at this
    omega
  obtain ⟨b, hb, hqb⟩ := (hq'.dvd_finsetProd_iff _).1 h
  exact ⟨b, hb, hq.associated_of_dvd (hB.irreducible b hb) (hq'.dvd_of_dvd_pow hqb)⟩

/-- Irreducible bases of the same family agree up to associates. -/
theorem exists_associated (hB : F.IsIrreducibleBasis B) (hB' : F.IsIrreducibleBasis B')
    (hb : b ∈ B) : ∃ b' ∈ B', Associated b b' :=
  (hB'.exists_associated_iff (hB.irreducible b hb) (hB.natDegree_pos b hb)).2
    (hB.exists_dvd b hb)

/-- Each member of an irreducible basis is a unit multiple of a member of any other irreducible
basis of the same family. -/
theorem exists_eq_C_mul (hB : F.IsIrreducibleBasis B) (hB' : F.IsIrreducibleBasis B')
    (hb : b ∈ B) : ∃ b' ∈ B', ∃ r : D, IsUnit r ∧ b = C r * b' := by
  have := (hB.irreducible b hb).nontrivial_coeff
  have : IsDomain D := TauCeti.isDomain_of_isGCDMonoid
  obtain ⟨b', hb', hbb'⟩ := hB.exists_associated hB' hb
  obtain ⟨u, hu⟩ := hbb'.symm
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.1 u.isUnit
  exact ⟨b', hb', r, hr, by rw [← hu, ← hru, mul_comm]⟩

/-- Irreducible bases of the same family have the same number of members. -/
theorem card_eq (hB : F.IsIrreducibleBasis B) (hB' : F.IsIrreducibleBasis B') :
    B.card = B'.card := by
  classical
  have hinj {B : Finset D[X]} (hB : F.IsIrreducibleBasis B) : Set.InjOn Associates.mk B :=
    fun b hb b' hb' h ↦ hB.eq_of_associated b hb b' hb' (Associates.mk_eq_mk_iff_associated.1 h)
  have himage : B.image Associates.mk = B'.image Associates.mk := by
    ext a
    simp only [mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨b', hb', h⟩ := hB.exists_associated hB' hb
      exact ⟨b', hb', (Associates.mk_eq_mk_iff_associated.2 h).symm⟩
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨b, hb, h⟩ := hB'.exists_associated hB hb'
      exact ⟨b, hb, (Associates.mk_eq_mk_iff_associated.2 h).symm⟩
  rw [← card_image_of_injOn (hinj hB), ← card_image_of_injOn (hinj hB'), himage]

/-- The discriminant of a member of an irreducible basis is associated to the discriminant of a
member of any other irreducible basis of the same family. -/
theorem exists_associated_discr (hB : F.IsIrreducibleBasis B) (hB' : F.IsIrreducibleBasis B')
    (hb : b ∈ B) : ∃ c ∈ B', Associated b.discr c.discr := by
  have := (hB.irreducible b hb).nontrivial_coeff
  have : IsDomain D := TauCeti.isDomain_of_isGCDMonoid
  obtain ⟨c, hc, r, hr, rfl⟩ := hB.exists_eq_C_mul hB' hb
  refine ⟨c, hc, ?_⟩
  rw [Polynomial.discr_C_mul _ hr.ne_zero]
  exact associated_unit_mul_left _ _ (hr.pow _)

/-- The resultant of two distinct members of an irreducible basis is associated to the resultant
of two distinct members of any other irreducible basis of the same family. -/
theorem exists_associated_resultant (hB : F.IsIrreducibleBasis B)
    (hB' : F.IsIrreducibleBasis B') (hb : b ∈ B) (hb' : b' ∈ B) (hne : b ≠ b') :
    ∃ c ∈ B', ∃ c' ∈ B', c ≠ c' ∧ Associated (resultant b b') (resultant c c') := by
  obtain ⟨c, hc, r, hr, rfl⟩ := hB.exists_eq_C_mul hB' hb
  obtain ⟨c', hc', r', hr', rfl⟩ := hB.exists_eq_C_mul hB' hb'
  -- distinct members of `B` are not associated, so neither are the members of `B'` they are
  -- unit multiples of
  have hne' : c ≠ c' := by
    rintro rfl
    exact hne <| hB.eq_of_associated _ hb _ hb' <|
      (associated_unit_mul_left _ _ (isUnit_C.2 hr)).trans
        (associated_unit_mul_right _ _ (isUnit_C.2 hr'))
  refine ⟨c, hc, c', hc', hne', ?_⟩
  rw [natDegree_C_mul_of_isUnit hr, natDegree_C_mul_of_isUnit hr', resultant_C_mul_left,
    resultant_C_mul_right, ← mul_assoc]
  exact associated_unit_mul_left _ _ ((hr.pow _).mul (hr'.pow _))

section FractionField

variable (K : Type*) [Field K] [Algebra D K] [IsFractionRing D K]

/-- By Gauss's lemma, the members of an irreducible basis stay irreducible over the fraction
field. -/
theorem irreducible_map (hB : F.IsIrreducibleBasis B) (hb : b ∈ B) :
    Irreducible (b.map (algebraMap D K)) := by
  have := (hB.irreducible b hb).nontrivial_coeff
  have : IsDomain D := TauCeti.isDomain_of_isGCDMonoid
  exact (hB.isPrimitive hb).irreducible_iff_irreducible_map_fraction_map.1 (hB.irreducible b hb)

end FractionField

end IsIrreducibleBasis

end Finset

namespace Polynomial

variable {D : Type*} [CommRing D] [IsGCDMonoid D]

/-- Over a GCD domain, every polynomial is a constant times a product of irreducible
polynomials of positive degree. The zero polynomial is included by taking the constant zero. -/
theorem exists_eq_C_mul_prod_irreducible (f : D[X]) :
    ∃ (c : D) (s : Multiset D[X]),
      (∀ q ∈ s, Irreducible q ∧ 0 < q.natDegree) ∧ f = C c * s.prod := by
  rcases subsingleton_or_nontrivial D with hD | hD
  · exact ⟨0, 0, by simp, Subsingleton.elim _ _⟩
  have : IsDomain D := TauCeti.isDomain_of_isGCDMonoid
  classical
  let := Classical.arbitrary (NormalizedGCDMonoid D)
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hf : f.natDegree = 0
    · exact ⟨f.coeff 0, 0, by simp, by simpa using eq_C_of_natDegree_eq_zero hf⟩
    have hp := f.isPrimitive_primPart
    have hd : 0 < f.primPart.natDegree := by
      simpa only [natDegree_primPart] using Nat.pos_of_ne_zero hf
    rcases irreducible_or_factor (fun h ↦ hd.ne' (natDegree_eq_zero_of_isUnit h)) with
      hi | ⟨g, h, hg, hh, heq⟩
    · exact ⟨f.content, {f.primPart}, by simpa using And.intro hi hd,
        by simpa using f.eq_C_content_mul_primPart⟩
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (heq ▸ hp.ne_zero)
    have hh0 : h ≠ 0 := right_ne_zero_of_mul (heq ▸ hp.ne_zero)
    -- A nonunit factor of the primitive part cannot be constant.
    have hpos (q : D[X]) (hq : q ∣ f.primPart) (hu : ¬IsUnit q) : 0 < q.natDegree := by
      by_contra hdeg
      have hqC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hdeg)
      apply hu
      rw [hqC, isUnit_C]
      exact (isPrimitive_of_dvd hp hq) _ (by rw [← hqC])
    have hdeg : f.natDegree = g.natDegree + h.natDegree := by
      rw [← f.natDegree_primPart, heq, natDegree_mul hg0 hh0]
    obtain ⟨cg, sg, hsg, hgfact⟩ := ih g.natDegree (by
      have := hpos h (heq ▸ dvd_mul_left h g) hh
      omega) g rfl
    obtain ⟨ch, sh, hsh, hhfact⟩ := ih h.natDegree (by
      have := hpos g (heq ▸ dvd_mul_right g h) hg
      omega) h rfl
    refine ⟨f.content * cg * ch, sg + sh, ?_, ?_⟩
    · intro q hq
      exact (Multiset.mem_add.mp hq).elim (hsg q) (hsh q)
    · calc
        f = C f.content * f.primPart := f.eq_C_content_mul_primPart
        _ = C (f.content * cg * ch) * (sg + sh).prod := by
          rw [heq, hgfact, hhfact, Multiset.prod_add, C_mul, C_mul]
          ring

omit [IsGCDMonoid D] in
/-- **Factorization over the fraction field, without denominators.** Over any domain `D` with
fraction field `K`, every polynomial has a multiple by a nonzero constant that is a constant times a
product of polynomials over `D` irreducible over `K`. The zero polynomial is included by taking the
second constant zero. -/
theorem exists_C_mul_eq_C_mul_prod_irreducible_map (K : Type*) [Field K] [Algebra D K]
    [IsFractionRing D K] (f : D[X]) :
    ∃ (b c : D) (s : Multiset D[X]), b ≠ 0 ∧ (∀ q ∈ s, Irreducible (q.map (algebraMap D K))) ∧
      C b * f = C c * s.prod := by
  classical
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  have : IsDomain D := hinj.isDomain
  have key (N : Multiset K[X]) (hN : ∀ p ∈ N, Irreducible p) : ∃ (b : D) (s : Multiset D[X]),
      b ≠ 0 ∧ (∀ q ∈ s, Irreducible (q.map (algebraMap D K))) ∧
        s.prod.map (algebraMap D K) = C (algebraMap D K b) * N.prod := by
    induction N using Multiset.induction_on with
    | empty => exact ⟨1, 0, one_ne_zero, by simp, by simp⟩
    | cons p N ih =>
      rw [Multiset.forall_mem_cons] at hN
      obtain ⟨b, s, hb, hs, h⟩ := ih hN.2
      obtain ⟨d, hd, hdp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors D) p
      have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
      rw [algebra_compatible_smul K, smul_eq_C_mul] at hdp
      refine ⟨d * b, IsLocalization.integerNormalization (nonZeroDivisors D) p ::ₘ s,
        mul_ne_zero hd0 hb, Multiset.forall_mem_cons.mpr ⟨?_, hs⟩, ?_⟩
      · rw [hdp]
        exact (irreducible_isUnit_mul (isUnit_C.mpr ((map_ne_zero_iff _ hinj).mpr hd0).isUnit)).mpr
          hN.1
      · rw [Multiset.prod_cons, Multiset.prod_cons, Polynomial.map_mul, hdp, h, map_mul, C_mul,
          mul_mul_mul_comm]
  by_cases hf : f = 0
  · exact ⟨1, 0, 0, one_ne_zero, by simp, by simp [hf]⟩
  obtain ⟨b, s, hb, hs, h⟩ := key
    (UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap D K)))
    fun p hp ↦ UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
  refine ⟨b, f.leadingCoeff, s, hb, hs, Polynomial.map_injective _ hinj ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, h, mul_left_comm,
    ← leadingCoeff_map_of_injective hinj, leadingCoeff_mul_prod_normalizedFactors]

end Polynomial

namespace Finset

variable {D : Type*} [CommRing D] [IsGCDMonoid D]

/-- Every finite family of polynomials over a GCD domain has an irreducible basis. -/
theorem exists_isIrreducibleBasis (F : Finset D[X]) : ∃ B, F.IsIrreducibleBasis B := by
  rcases subsingleton_or_nontrivial D with hD | hD
  · exact ⟨∅, by simp, by simp, by simp, fun f _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩, by simp⟩
  have : IsDomain D := TauCeti.isDomain_of_isGCDMonoid
  classical
  choose c factors hirr hfactor using (exists_eq_C_mul_prod_irreducible (D := D))
  -- Collect the positive-degree irreducible factors of the nonzero members of `F`.
  let S := (F.filter (· ≠ 0)).biUnion fun f ↦ (factors f).toFinset
  have mem_S {q : D[X]} : q ∈ S ↔ ∃ f ∈ F, f ≠ 0 ∧ q ∈ factors f := by
    simp [S, and_assoc]
  -- one representative of each associate class
  let rep : D[X] → D[X] := fun q ↦ Quot.out (Associates.mk q)
  have hrep (q : D[X]) : Associated (rep q) q :=
    Associates.mk_eq_mk_iff_associated.1 (Associates.quot_out _)
  refine ⟨S.image rep, ⟨?_, ?_, ?_, fun f hf ↦ ?_, ?_⟩⟩
  · simp only [mem_image, mem_S]
    rintro _ ⟨q, ⟨f, -, -, hq⟩, rfl⟩
    exact (hrep q).symm.irreducible (hirr f q hq).1
  · simp only [mem_image, mem_S]
    rintro _ ⟨q, ⟨f, -, -, hq⟩, rfl⟩
    rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hrep q))]
    exact (hirr f q hq).2
  · simp only [mem_image]
    rintro _ ⟨q, -, rfl⟩ _ ⟨q', -, rfl⟩ h
    rw [← Associates.mk_eq_mk_iff_associated, Associates.quot_out, Associates.quot_out] at h
    simp only [rep, h]
  · by_cases hf0 : f = 0
    · exact ⟨0, 0, by simp [hf0]⟩
    set m := factors f
    -- replace each factor by its representative, and collect equal representatives
    have hprod : (m.map rep).prod = ∏ b ∈ S.image rep, b ^ (m.map rep).count b := by
      refine Finset.prod_multiset_count_of_subset (m.map rep) (S.image rep) fun b hb ↦ ?_
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hb)
      exact mem_image_of_mem rep (mem_S.2 ⟨f, hf, hf0, hq⟩)
    obtain ⟨u, hu⟩ : Associated (m.map rep).prod m.prod := by
      rw [← Associates.mk_eq_mk_iff_associated, ← Associates.prod_mk, ← Associates.prod_mk,
        Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun q _ ↦ Associates.quot_out _)
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
    refine ⟨c f * r, fun b ↦ (m.map rep).count b, ?_⟩
    calc
      f = C (c f) * m.prod := hfactor f
      _ = C (c f * r) * ∏ b ∈ S.image rep, b ^ (m.map rep).count b := by
        rw [← hu, ← hr, ← hprod, C_mul]
        ring
  · simp only [mem_image, mem_S]
    rintro _ ⟨q, ⟨f, hf, hf0, hq⟩, rfl⟩
    refine ⟨f, hf, hf0, (hrep q).dvd.trans ?_⟩
    rw [hfactor f]
    exact (Multiset.dvd_prod hq).mul_left _

end Finset
