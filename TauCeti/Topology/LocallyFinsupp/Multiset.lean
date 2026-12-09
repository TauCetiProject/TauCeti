/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinsupp
import Mathlib.Data.Finsupp.Multiset

/-!
# Multisets representing nonnegative divisors

On a compact set a locally finitely supported nonnegative integer function can be read as
multiplicities in a finite multiset. This lets one apply multiset inequalities to divisor sums.
-/

public section

namespace Function.locallyFinsuppWithin

/-- A nonnegative integer function with locally finite support on a compact domain has a
multiset of its points with the prescribed multiplicities. -/
theorem exists_multiset_count_eq {X : Type*} [TopologicalSpace X] [T2Space X] [DecidableEq X]
    {U : Set X} (D : locallyFinsuppWithin U ℤ) (hU : IsCompact U) (hD : 0 ≤ D) :
    ∃ M : Multiset X, ∀ x, (M.count x : ℤ) = D x := by
  classical
  have hs := D.support_mapRange_subset (f := Int.toNat) (hf := rfl)
  let F := Finsupp.ofSupportFinite (fun x ↦ (D x).toNat) ((D.finiteSupport hU).subset hs)
  refine ⟨F.toMultiset, fun x ↦ ?_⟩
  rw [Finsupp.count_toMultiset, Finsupp.ofSupportFinite_coe]
  exact Int.toNat_of_nonneg (hD x)

end Function.locallyFinsuppWithin
