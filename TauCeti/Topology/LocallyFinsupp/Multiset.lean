/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Topology.LocallyFinsupp
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Multisets of points of positive multiplicity

An integer-valued function with locally finite support on a compact set represents a finite
multiset by retaining its positive multiplicities. This allows effective divisors, including
those obtained by subtracting part of a zero divisor, to be used in multiset sums.
-/

public section

namespace Function.locallyFinsuppWithin

variable {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X}

/-- The multiset on a compact set with one copy per unit of positive multiplicity of `D`.
Negative multiplicities are omitted. -/
noncomputable def positiveMultiset (D : locallyFinsuppWithin U ℤ) (hU : IsCompact U) :
    Multiset X :=
  (Finsupp.ofSupportFinite (fun x ↦ (D x).toNat)
    ((D.finiteSupport hU).subset (fun x hx ↦ by
      simp only [mem_support] at hx ⊢
      exact fun h ↦ hx (by simp [h])))).toMultiset

/-- The multiplicity of a point is the positive part of the coefficient there. -/
@[simp] theorem count_positiveMultiset [DecidableEq X] (D : locallyFinsuppWithin U ℤ)
    (hU : IsCompact U) (x : X) : (D.positiveMultiset hU).count x = (D x).toNat := by
  simp [positiveMultiset]

/-- Exactly the points of positive coefficient occur in the multiset. -/
@[simp] theorem mem_positiveMultiset (D : locallyFinsuppWithin U ℤ) (hU : IsCompact U) (x : X) :
    x ∈ D.positiveMultiset hU ↔ 0 < D x := by
  classical
  rw [← Multiset.count_pos, count_positiveMultiset]
  omega

/-- Summing over the multiset is summing with the positive parts of the coefficients as weights. -/
theorem sum_map_positiveMultiset {M : Type*} [AddCommMonoid M]
    (D : locallyFinsuppWithin U ℤ) (hU : IsCompact U) (f : X → M) :
    ((D.positiveMultiset hU).map f).sum = ∑ᶠ x, (D x).toNat • f x := by
  classical
  rw [← Multiset.finsum_count_nsmul_eq_sum_map]
  simp only [count_positiveMultiset]

end Function.locallyFinsuppWithin
