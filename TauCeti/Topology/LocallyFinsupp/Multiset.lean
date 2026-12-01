/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyFinsupp.Compact
import Mathlib.Data.Finsupp.Multiset
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Multisets representing divisors

On a compact set an integer function with locally finite support represents a finite multiset
by retaining its positive multiplicities. This lets one apply multiset inequalities to divisor
sums.
-/

public section

namespace Function.locallyFinsuppWithin

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- The multiset on a compact set with one copy per unit of positive multiplicity of `D`.
Negative multiplicities are omitted. -/
noncomputable def positiveMultiset (D : locallyFinsuppWithin U ℤ) (hU : IsCompact U) : Multiset X :=
  (Finsupp.ofSupportFinite _
    (D.hasFiniteSupport_comp_of_isCompact hU (f := fun _ ↦ Int.toNat)
      (fun _ ↦ Int.toNat_zero))).toMultiset

/-- The multiplicity of a point is the positive part of the coefficient there. -/
@[simp] theorem count_positiveMultiset [DecidableEq X] (D : locallyFinsuppWithin U ℤ)
    (hU : IsCompact U) (x : X) : (D.positiveMultiset hU).count x = (D x).toNat := by
  rw [positiveMultiset, Finsupp.count_toMultiset]
  rfl

/-- Exactly the points of positive coefficient occur in the multiset. -/
@[simp] theorem mem_positiveMultiset (D : locallyFinsuppWithin U ℤ) (hU : IsCompact U) (x : X) :
    x ∈ D.positiveMultiset hU ↔ 0 < D x := by
  classical
  rw [← Multiset.count_pos, count_positiveMultiset]
  omega

/-- The cardinality is the sum of the positive parts of the coefficients. -/
@[simp] theorem card_positiveMultiset (D : locallyFinsuppWithin U ℤ) (hU : IsCompact U) :
    (D.positiveMultiset hU).card = ∑ᶠ x, (D x).toNat := by
  classical
  simpa only [Nat.cast_id, count_positiveMultiset] using
    (Multiset.finsum_count_eq_card (R := ℕ) (D.positiveMultiset hU)).symm

/-- Summing over the multiset is summing with the positive parts of the coefficients as weights. -/
theorem sum_map_positiveMultiset {M : Type*} [AddCommMonoid M]
    (D : locallyFinsuppWithin U ℤ) (hU : IsCompact U) (f : X → M) :
    ((D.positiveMultiset hU).map f).sum = ∑ᶠ x, (D x).toNat • f x := by
  classical
  rw [← Multiset.finsum_count_nsmul_eq_sum_map]
  simp only [count_positiveMultiset]

/-- A nonnegative integer function with locally finite support on a compact domain has a
multiset of its points with the prescribed multiplicities. -/
theorem exists_multiset_count_eq [DecidableEq X] (D : locallyFinsuppWithin U ℤ) (hU : IsCompact U)
    (hD : 0 ≤ D) : ∃ M : Multiset X, ∀ x, (M.count x : ℤ) = D x := by
  exact ⟨D.positiveMultiset hU, fun x ↦ by rw [count_positiveMultiset, Int.toNat_of_nonneg (hD x)]⟩

end Function.locallyFinsuppWithin
