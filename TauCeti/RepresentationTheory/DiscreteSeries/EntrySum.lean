/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.CenterSystem
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sums over the entries of a center system

Separation lets a sum over parameter entries split into a sum over the stem and one sum for
each selected block, without counting any entry twice.
-/

public section

open Finset

namespace TauCeti.DiscreteSeries.CenterSystem

/-- In a separated system, summing over a parameter's entries is the sum over its stem and
its selected blocks. -/
theorem IsSeparated.sum_entries {C G : Type*} [AddCommMonoid G] {K : CenterSystem C} {h : ℕ}
    (hK : K.IsSeparated h) (B : Finset C) (f : ℤ → G) :
    ∑ y ∈ K.entries B, f y = (∑ y ∈ K.stem, f y) +
      ∑ c ∈ B, ∑ y ∈ centeredBlock (K.center c) (K.length c), f y := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert c B hc ih =>
    have hd : Disjoint (K.entries B) (centeredBlock (K.center c) (K.length c)) :=
      disjoint_left.mpr fun y hy hy' ↦ by
        have hdist := hK.le_abs_sub_of_mem_entries hc hy
        have hblock := (mem_doubledBlock.mp (mem_centeredBlock.mp hy')).1
        omega
    rw [entries_insert, sum_union hd, ih, sum_insert hc]
    ac_rfl

end TauCeti.DiscreteSeries.CenterSystem
