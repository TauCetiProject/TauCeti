/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.IsPrimePow
public import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct

/-!
# Prime powers and distinct factors

Counting distinct factors detects prime powers of normalized elements. In particular this
detects powers of a single irreducible in the factorization of a monic polynomial.
-/

public section

namespace UniqueFactorizationMonoid

/-- A normalized element is a positive power of a prime exactly when it has one distinct
normalized factor. Normalization rules out an extra unit multiplying the power. -/
theorem isPrimePow_iff_card_toFinset_normalizedFactors_eq_one {α : Type*}
    [CommMonoidWithZero α] [StrongNormalizationMonoid α] [UniqueFactorizationMonoid α]
    [DecidableEq α] {a : α} (ha : normalize a = a) :
    IsPrimePow a ↔ (normalizedFactors a).toFinset.card = 1 := by
  constructor
  · rintro ⟨p, n, hp, hn, rfl⟩
    rw [normalizedFactors_of_irreducible_pow hp.irreducible, Multiset.toFinset_replicate,
      ite_eq_right hn.ne', Finset.card_singleton]
  · intro h
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hm : p ∈ normalizedFactors a := Multiset.mem_toFinset.mp (by simp [hp])
    have ha₀ : a ≠ 0 := by rintro rfl; simp at hm
    refine ⟨p, _, prime_of_normalized_factor _ hm, Multiset.count_pos.mpr hm, ?_⟩
    simpa only [Finset.prod_singleton] using
      TauCeti.finset_prod_pow_count_normalizedFactors ha₀ ha hp.subset

end UniqueFactorizationMonoid
