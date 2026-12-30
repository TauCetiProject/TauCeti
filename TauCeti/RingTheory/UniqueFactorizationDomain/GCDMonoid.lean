/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic

/-!
# Gcds as products of normalized factors

Let `f` be a nonzero element of a unique factorization monoid with a normalized gcd whose
normalization is multiplicative. If the normalized factors of `f` that divide `P` have no
duplicates, then the gcd of `P` with `f` is their product. In particular, this holds for every
`P` when `f` is squarefree.

## Main results

* `UniqueFactorizationMonoid.gcd_eq_prod_filter_normalizedFactors`: for `f ≠ 0`, `gcd P f` is the
  product of the normalized factors of `f` that divide `P`, when these have no duplicates.
* `Squarefree.gcd_eq_prod_filter_normalizedFactors`: for `f` squarefree, `gcd P f` is the product
  of the normalized factors of `f` that divide `P`.
* `Squarefree.nodup_filter_normalizedFactors`: for `f` squarefree, the normalized factors of `f`
  that satisfy a predicate have no duplicates.

## References

* B. J. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), commit `be3d095`,
  `POLY/FactorizationAlgorithms/Basic.lean`, a prior formalization. Its theorem
  `gcd_eq_prod_filter_normalizedFactors` is the statement for a squarefree polynomial over a
  field. `Squarefree.gcd_eq_prod_filter_normalizedFactors` is that statement in a unique
  factorization monoid, and `UniqueFactorizationMonoid.gcd_eq_prod_filter_normalizedFactors`
  weakens its hypothesis.
-/

public section

namespace UniqueFactorizationMonoid

variable {α : Type*} [CommMonoidWithZero α] [StrongNormalizedGCDMonoid α]
  [UniqueFactorizationMonoid α]

/-- If `f ≠ 0` and the normalized factors of `f` that divide `P` have no duplicates, then
`gcd P f` is their product. -/
theorem gcd_eq_prod_filter_normalizedFactors {f : α} (hf : f ≠ 0) (P : α)
    [DecidablePred (· ∣ P)] (hnodup : ((normalizedFactors f).filter (· ∣ P)).Nodup) :
    gcd P f = ((normalizedFactors f).filter (· ∣ P)).prod := by
  nontriviality α
  have hg : gcd P f ≠ 0 := gcd_ne_zero_of_right hf
  have hle : normalizedFactors (gcd P f) ≤ (normalizedFactors f).filter (· ∣ P) :=
    Multiset.le_filter.mpr
      ⟨(dvd_iff_normalizedFactors_le_normalizedFactors hg hf).mp (gcd_dvd_right P f),
        fun _ hp ↦ (dvd_of_mem_normalizedFactors hp).trans (gcd_dvd_left P f)⟩
  -- Both multisets are duplicate-free, so it suffices to compare their members.
  have hfac : normalizedFactors (gcd P f) = (normalizedFactors f).filter (· ∣ P) := by
    refine ((Multiset.nodup_of_le hle hnodup).ext hnodup).mpr fun p ↦ ?_
    rw [Multiset.mem_filter, mem_normalizedFactors_iff' hg, mem_normalizedFactors_iff' hf,
      dvd_gcd_iff]
    tauto
  rw [← hfac, prod_normalizedFactors_eq hg, normalize_gcd]

end UniqueFactorizationMonoid

namespace Squarefree

open UniqueFactorizationMonoid

variable {α : Type*} [CommMonoidWithZero α] [UniqueFactorizationMonoid α]

/-- If `f` is squarefree, then the normalized factors of `f` that satisfy `p` have no
duplicates. -/
theorem nodup_filter_normalizedFactors [NormalizationMonoid α] {f : α} (hsq : Squarefree f)
    (p : α → Prop) [DecidablePred p] : ((normalizedFactors f).filter p).Nodup := by
  obtain _ | _ := subsingleton_or_nontrivial α
  · simp [Subsingleton.elim f 0]
  · exact ((squarefree_iff_nodup_normalizedFactors hsq.ne_zero).mp hsq).filter p

/-- If `f` is squarefree, then `gcd P f` is the product of the normalized factors of `f` that
divide `P`. -/
theorem gcd_eq_prod_filter_normalizedFactors [StrongNormalizedGCDMonoid α] {f : α}
    (hsq : Squarefree f) (P : α) [DecidablePred (· ∣ P)] :
    gcd P f = ((normalizedFactors f).filter (· ∣ P)).prod := by
  nontriviality α
  exact UniqueFactorizationMonoid.gcd_eq_prod_filter_normalizedFactors hsq.ne_zero P
    (hsq.nodup_filter_normalizedFactors _)

end Squarefree
