/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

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

* `UniqueFactorizationMonoid.card_normalizedFactors_eq_one_iff`: `a` has exactly one normalized
  factor, counted with multiplicity, if and only if `a` is irreducible.
* `UniqueFactorizationMonoid.normalizedFactors_map_mulEquiv`: normalized factors are compatible
  with multiplicative equivalences that commute with the normalizations.
-/

public section

namespace UniqueFactorizationMonoid

variable {α : Type*} [CommMonoidWithZero α] [NormalizationMonoid α] [UniqueFactorizationMonoid α]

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

/-- A multiplicative equivalence `f` that commutes with `normalize` maps the multiset of
normalized factors of `a` to that of `f a`. -/
theorem normalizedFactors_map_mulEquiv {β F : Type*} [CommMonoidWithZero β]
    [NormalizationMonoid β] [UniqueFactorizationMonoid β] [EquivLike F α β] [MulEquivClass F α β]
    {f : F} (hf : ∀ x, normalize (f x) = f (normalize x)) (a : α) :
    normalizedFactors (f a) = (normalizedFactors a).map f := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [← ((prod_normalizedFactors ha).map f).normalizedFactors_eq, map_multiset_prod,
    normalizedFactors_prod_eq _ (Multiset.forall_mem_map_iff.mpr fun x hx ↦
      (MulEquiv.irreducible_iff f).mpr (irreducible_of_normalized_factor x hx)), Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx ↦ by
    rw [Function.comp_apply, hf, normalize_normalized_factor x hx]

end UniqueFactorizationMonoid
