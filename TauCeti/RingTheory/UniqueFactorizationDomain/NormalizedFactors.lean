/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct

/-!
# Complements on normalized factors

In a unique factorization monoid with a normalization, an element is irreducible exactly when its
normalized factors, counted with multiplicity, consist of a single element. This complements
Mathlib's `UniqueFactorizationMonoid.normalizedFactors_irreducible`, which computes the normalized
factors of an irreducible element.

A multiplicative equivalence that commutes with the normalizations maps the normalized factors of
an element, with their multiplicities, to those of its image. Mathlib's
`UniqueFactorizationMonoid.normalizedFactorsEquiv` is the underlying bijection of sets of factors.

## Main results

* `UniqueFactorizationMonoid.irreducible_of_mem_primeFactors`, `dvd_of_mem_primeFactors` and
  `finiteMultiplicity_of_mem_primeFactors` in the same namespace: each `p ∈ primeFactors a` is
  irreducible and divides `a`, with finite multiplicity.
* `UniqueFactorizationMonoid.card_normalizedFactors_eq_one_iff`: `a` has exactly one normalized
  factor, counted with multiplicity, if and only if `a` is irreducible.
* `Squarefree.nodup_filter_normalizedFactors`: for `f` squarefree, the normalized factors of `f`
  that satisfy a predicate have no duplicates.
* `UniqueFactorizationMonoid.isPrimePow_iff_card_primeFactors_eq_one`: a normalized
  element is a prime power if and only if it has exactly one distinct normalized factor.
* `UniqueFactorizationMonoid.normalizedFactors_map_of_forall_mem`: a monoid homomorphism
  preserves the factor multiset of a nonzero element if each factor maps to a normalized
  irreducible.
* `UniqueFactorizationMonoid.normalizedFactors_map_mulEquiv`: normalized factors are compatible
  with multiplicative equivalences that commute with the normalizations.
* `UniqueFactorizationMonoid.normalizedFactors_gcd`: the normalized factors of the gcd of two
  nonzero elements are the common ones, each with the smaller of its two multiplicities.
-/

public section

namespace UniqueFactorizationMonoid

variable {α : Type*} [CommMonoidWithZero α] [NormalizationMonoid α] [UniqueFactorizationMonoid α]

/-- Every element of `primeFactors a` is irreducible. -/
theorem irreducible_of_mem_primeFactors {a p : α} (hp : p ∈ primeFactors a) : Irreducible p :=
  irreducible_of_normalized_factor p (mem_primeFactors.mp hp)

/-- Every element of `primeFactors a` divides `a`. -/
theorem dvd_of_mem_primeFactors {a p : α} (hp : p ∈ primeFactors a) : p ∣ a :=
  dvd_of_mem_normalizedFactors (mem_primeFactors.mp hp)

/-- Every `p ∈ primeFactors a` has finite multiplicity in `a`. -/
theorem finiteMultiplicity_of_mem_primeFactors {a p : α} (hp : p ∈ primeFactors a) :
    FiniteMultiplicity p a :=
  .of_prime_left (irreducible_of_mem_primeFactors hp).prime (by rintro rfl; simp at hp)

/-- An element of a unique factorization monoid has exactly one normalized factor, counted with
multiplicity, if and only if it is irreducible. -/
theorem card_normalizedFactors_eq_one_iff {a : α} :
    (normalizedFactors a).card = 1 ↔ Irreducible a := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [normalizedFactors_irreducible h, Multiset.card_singleton]⟩
  obtain ⟨q, hq⟩ := Multiset.card_eq_one.mp h
  have ha : a ≠ 0 := by rintro rfl; simp at h
  -- `a` is associated to the product of its normalized factors, which is the irreducible `q`.
  have hprod := prod_normalizedFactors ha
  rw [hq, Multiset.prod_singleton] at hprod
  exact hprod.irreducible
    (irreducible_of_normalized_factor q (hq ▸ Multiset.mem_singleton_self q))

/-- If `f` is squarefree, then the normalized factors of `f` that satisfy `p` have no
duplicates. -/
theorem _root_.Squarefree.nodup_filter_normalizedFactors {f : α} (hsq : Squarefree f)
    (p : α → Prop) [DecidablePred p] : ((normalizedFactors f).filter p).Nodup :=
  (normalizedFactors_nodup hsq.isRadical).filter p

/-- A normalized element is a positive power of a prime exactly when it has one distinct
normalized factor. Normalization rules out an extra unit multiplying the power. -/
theorem isPrimePow_iff_card_primeFactors_eq_one {α : Type*}
    [CommMonoidWithZero α] [StrongNormalizationMonoid α] [UniqueFactorizationMonoid α]
    {a : α} (ha : normalize a = a) :
    IsPrimePow a ↔ (primeFactors a).card = 1 := by
  classical
  constructor
  · rintro ⟨p, n, hp, hn, rfl⟩
    rw [primeFactors_pow _ hn.ne', ← toFinset_normalizedFactors,
      normalizedFactors_irreducible hp.irreducible, Multiset.toFinset_singleton,
      Finset.card_singleton]
  · intro h
    rw [← toFinset_normalizedFactors] at h
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hm : p ∈ normalizedFactors a := Multiset.mem_toFinset.mp (by simp [hp])
    have ha₀ : a ≠ 0 := by rintro rfl; simp at hm
    refine ⟨p, _, prime_of_normalized_factor _ hm, Multiset.count_pos.mpr hm, ?_⟩
    simpa only [Finset.prod_singleton] using
      TauCeti.finset_prod_pow_count_normalizedFactors ha₀ ha hp.subset

/- Adapted from the proof of `UniqueFactorizationMonoid.normalizedFactors_map_mulEquiv`
in this module at commit `ace39dcd22ec4338d336f87187ccb7ba22c67cd4`. -/
/-- A monoid homomorphism maps the normalized factors of a nonzero element to those of its
image, with multiplicities, if it sends each such factor to a normalized irreducible. -/
theorem normalizedFactors_map_of_forall_mem {β F : Type*} [CommMonoidWithZero β]
    [NormalizationMonoid β] [UniqueFactorizationMonoid β] [FunLike F α β] [MonoidHomClass F α β]
    (f : F) {a : α} (ha : a ≠ 0)
    (hf : ∀ x ∈ normalizedFactors a, Irreducible (f x) ∧ normalize (f x) = f x) :
    normalizedFactors (f a) = (normalizedFactors a).map f := by
  rw [← ((prod_normalizedFactors ha).map f).normalizedFactors_eq, map_multiset_prod,
    normalizedFactors_prod_eq _ (Multiset.forall_mem_map_iff.mpr fun x hx ↦ (hf x hx).1),
    Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx ↦ (hf x hx).2

/-- A multiplicative equivalence `f` that commutes with `normalize` maps the multiset of
normalized factors of `a` to that of `f a`. -/
theorem normalizedFactors_map_mulEquiv {β F : Type*} [CommMonoidWithZero β]
    [NormalizationMonoid β] [UniqueFactorizationMonoid β] [EquivLike F α β] [MulEquivClass F α β]
    {f : F} (hf : ∀ x, normalize (f x) = f (normalize x)) (a : α) :
    normalizedFactors (f a) = (normalizedFactors a).map f := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  refine normalizedFactors_map_of_forall_mem f ha fun x hx ↦
    ⟨(MulEquiv.irreducible_iff f).mpr (irreducible_of_normalized_factor x hx), ?_⟩
  rw [hf, normalize_normalized_factor x hx]

/-- The normalized factors of a gcd of two nonzero elements are the intersection of their
multisets of normalized factors: each multiplicity is the minimum of the two. -/
theorem normalizedFactors_gcd {α : Type*} [CommMonoidWithZero α] [NormalizationMonoid α]
    [UniqueFactorizationMonoid α] [GCDMonoid α] [DecidableEq α] {a b : α} (ha : a ≠ 0)
    (hb : b ≠ 0) : normalizedFactors (gcd a b) = normalizedFactors a ∩ normalizedFactors b := by
  have hab : gcd a b ≠ 0 := gcd_ne_zero_of_left ha
  refine le_antisymm (Multiset.le_inter
    ((dvd_iff_normalizedFactors_le_normalizedFactors hab ha).mp (gcd_dvd_left a b))
    ((dvd_iff_normalizedFactors_le_normalizedFactors hab hb).mp (gcd_dvd_right a b))) ?_
  -- The product `c` of the common normalized factors is a common divisor.
  set s := normalizedFactors a ∩ normalizedFactors b
  have hmem {p : α} (hp : p ∈ s) : p ∈ normalizedFactors a := (Multiset.mem_inter.mp hp).1
  have hs : normalizedFactors s.prod = s := by
    rw [normalizedFactors_prod_eq _ fun p hp ↦ irreducible_of_normalized_factor p (hmem hp),
      Multiset.map_congr rfl fun p hp ↦ normalize_normalized_factor p (hmem hp), Multiset.map_id']
  have : Nontrivial α := nontrivial_of_ne a 0 ha
  have hs0 : s.prod ≠ 0 := prod_ne_zero_of_subset_normalizedFactors fun _ ↦ hmem
  rw [← hs, ← dvd_iff_normalizedFactors_le_normalizedFactors hs0 hab]
  refine dvd_gcd ?_ ?_
  · rw [dvd_iff_normalizedFactors_le_normalizedFactors hs0 ha, hs]
    exact Multiset.inter_le_left
  · rw [dvd_iff_normalizedFactors_le_normalizedFactors hs0 hb, hs]
    exact Multiset.inter_le_right

end UniqueFactorizationMonoid
