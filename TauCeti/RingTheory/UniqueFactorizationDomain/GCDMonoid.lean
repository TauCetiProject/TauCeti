/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Gcds with a squarefree element

For a squarefree element `f` of a unique factorization monoid with a normalized gcd whose
normalization is multiplicative, the gcd of any `P` with `f` is the product of the normalized
factors of `f` that divide `P`.

## Main results

* `UniqueFactorizationMonoid.gcd_eq_prod_filter_normalizedFactors`: for `f` squarefree,
  `gcd P f` is the product of the normalized factors of `f` that divide `P`.
-/

public section

namespace UniqueFactorizationMonoid

variable {α : Type*} [CommMonoidWithZero α] [StrongNormalizedGCDMonoid α]
  [UniqueFactorizationMonoid α]

/-- For a squarefree `f` and any `P`, `gcd P f` is the product of the normalized factors of `f`
that divide `P`. -/
theorem gcd_eq_prod_filter_normalizedFactors {f : α} (hsq : Squarefree f) (P : α)
    [DecidablePred (· ∣ P)] :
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
