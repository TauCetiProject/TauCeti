/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Signs in the Koszul cup product

The shuffle of two increasing lists of indices has one inversion for each
pair consisting of a left index and a smaller right index. Its sign is
multiplicative in disjoint unions in each argument.
-/

public section

open Finset

namespace TauCeti.ExteriorAlgebra

variable {ι : Type*} [LinearOrder ι] {S T : Finset ι}

/-- The sign for shuffling the left indices past the smaller right indices. -/
noncomputable def koszulCupSign (S T : Finset ι) : ℤˣ := ∏ i ∈ S, basisEraseSign i T

@[simp]
theorem koszulCupSign_empty_left (T : Finset ι) : koszulCupSign ∅ T = 1 := by
  simp [koszulCupSign]

@[simp]
theorem koszulCupSign_empty_right (S : Finset ι) : koszulCupSign S ∅ = 1 := by
  simp [koszulCupSign, basisEraseSign_eq_neg_one_pow_card_filter_lt]

@[simp]
theorem koszulCupSign_singleton_left (i : ι) (T : Finset ι) :
    koszulCupSign {i} T = basisEraseSign i T := by
  simp [koszulCupSign]

theorem koszulCupSign_union_left (h : Disjoint S T) (U : Finset ι) :
    koszulCupSign (S ∪ T) U = koszulCupSign S U * koszulCupSign T U :=
  prod_union h

theorem koszulCupSign_union_right (U : Finset ι) (h : Disjoint S T) :
    koszulCupSign U (S ∪ T) = koszulCupSign U S * koszulCupSign U T := by
  unfold koszulCupSign
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [basisEraseSign_eq_neg_one_pow_card_filter_lt, filter_union,
    card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)), pow_add]

theorem koszulCupSign_cocycle {U : Finset ι} (h : Disjoint S T) (k : Disjoint T U) :
    koszulCupSign S T * koszulCupSign (S ∪ T) U =
      koszulCupSign T U * koszulCupSign S (T ∪ U) := by
  rw [koszulCupSign_union_left h, koszulCupSign_union_right _ k]
  ac_rfl

theorem koszulCupSign_singleton_swap {i : ι} (h : i ∉ S) :
    koszulCupSign {i} S = (-1 : ℤˣ) ^ S.card * koszulCupSign S {i} := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [mem_insert, not_or] at h
    have he : Disjoint ({j} : Finset ι) S := disjoint_singleton_left.mpr hj
    rw [card_insert_of_notMem hj, pow_succ', ← singleton_union,
      koszulCupSign_union_left he, koszulCupSign_union_right _ he, ih h.2]
    have hswap : koszulCupSign {i} {j} = -koszulCupSign {j} {i} := by
      rcases lt_or_gt_of_ne h.1 with hlt | hgt
      · simp [basisEraseSign_eq_neg_one_pow_card_filter_lt, filter_singleton, hlt, hlt.not_gt]
      · simp [basisEraseSign_eq_neg_one_pow_card_filter_lt, filter_singleton, hgt, hgt.not_gt]
    rw [hswap, ← neg_one_mul]
    ac_rfl

end TauCeti.ExteriorAlgebra
