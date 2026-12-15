/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Irreducibility and gcds from the normalized factors

In a unique factorization monoid with a normalization, an element is irreducible exactly when its
normalized factors, counted with multiplicity, consist of a single element. This complements
Mathlib's `UniqueFactorizationMonoid.normalizedFactors_irreducible`, which computes the normalized
factors of an irreducible element.

For a squarefree element `f` of a unique factorization monoid with a normalized gcd, the gcd of
any `P` with `f` is the product of the normalized factors of `f` that divide `P`.

## Main results

* `UniqueFactorizationMonoid.card_normalizedFactors_eq_one_iff`: `a` has exactly one normalized
  factor, counted with multiplicity, if and only if `a` is irreducible.
* `UniqueFactorizationMonoid.gcd_eq_prod_filter_normalizedFactors`: for `f` squarefree,
  `gcd P f` is the product of the normalized factors of `f` that divide `P`.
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

/-- For a squarefree `f` and any `P`, `gcd P f` is the product of the normalized factors of `f`
that divide `P`. -/
theorem gcd_eq_prod_filter_normalizedFactors {α : Type*} [CommMonoidWithZero α]
    [StrongNormalizedGCDMonoid α] [UniqueFactorizationMonoid α] {f : α} (hsq : Squarefree f)
    (P : α) [DecidablePred (· ∣ P)] :
    gcd P f = ((normalizedFactors f).filter (· ∣ P)).prod := by
  nontriviality α
  have hf : f ≠ 0 := hsq.ne_zero
  have hg : gcd P f ≠ 0 := fun h ↦ hf ((gcd_eq_zero_iff P f).mp h).2
  have hnodup : (normalizedFactors f).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hf).mp hsq
  have hle : normalizedFactors (gcd P f) ≤ normalizedFactors f :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hg hf).mp (gcd_dvd_right P f)
  -- Both multisets are duplicate-free, so it suffices to compare their members.
  have hfac : normalizedFactors (gcd P f) = (normalizedFactors f).filter (· ∣ P) := by
    refine ((Multiset.nodup_of_le hle hnodup).ext (hnodup.filter _)).mpr fun p ↦ ?_
    rw [Multiset.mem_filter, mem_normalizedFactors_iff' hg, mem_normalizedFactors_iff' hf,
      dvd_gcd_iff]
    tauto
  rw [← hfac, prod_normalizedFactors_eq hg, normalize_gcd]

end UniqueFactorizationMonoid
