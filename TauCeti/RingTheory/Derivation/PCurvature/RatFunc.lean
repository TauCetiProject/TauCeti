/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Derivation
public import TauCeti.RingTheory.Derivation.PCurvature.RankOne
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Rank-one p-curvature on the rational function field

In prime characteristic, the connection `d/dX + a` has zero p-curvature exactly when
`a = -y'/y` for a nonzero rational function over the ground field. Over an algebraically
closed extension this amounts to a partial fraction expansion with only simple poles,
zero polynomial part and residues in the prime field. We express prime-field residues
as integer casts, so the criterion also gives the exponents for a product of linear factors.

This is the rational function criterion of Bostan, Caruso and Roques, *Algebraic solutions
of linear differential equations: an arithmetic approach* (2024), Proposition 3.3 and
Remark 3.13, extended from prime fields to arbitrary fields of positive characteristic.
The descent step uses `Derivation.exists_unit_horizontal_iff` over the ground field.
-/

public section

namespace TauCeti

/-- In characteristic `p`, the restricted power of the rational derivative vanishes. -/
@[simp]
theorem ratFuncD_pPow (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (ratFuncD K).pPow p = 0 := by
  rw [ratFuncD_def, Derivation.pPow_extendOfIsLocalization, Derivation.pPow_derivative']
  simp [Derivation.extendOfIsLocalization_zero]

end TauCeti

namespace RatFunc

open TauCeti (ratFuncD ratFuncMapRingHom ratFuncD_ratFuncMapRingHom ratFuncD_pPow ratFuncD_X)

variable {K : Type*} [Field K]

/-- The rank-one p-curvature of `d/dX + a` in positive characteristic. In characteristic
zero this formula has the default value `1 + a`. -/
noncomputable def pCurvature (a : RatFunc K) : RatFunc K :=
  a ^ ringChar K + (ratFuncD K)^[ringChar K - 1] a

theorem pCurvature_def (a : RatFunc K) :
    a.pCurvature = a ^ ringChar K + (ratFuncD K)^[ringChar K - 1] a :=
  (rfl)

/-- The rank-one formula in terms of a specified characteristic. -/
theorem pCurvature_eq (a : RatFunc K) (p : ℕ) [CharP K p] :
    a.pCurvature = a ^ p + (ratFuncD K)^[p - 1] a := by
  rw [pCurvature_def, ringChar.eq K p]

/-- Extending the coefficient field commutes with rank-one p-curvature. -/
@[simp]
theorem pCurvature_ratFuncMapRingHom (L : Type*) [Field L] [Algebra K L] (a : RatFunc K) :
    (ratFuncMapRingHom K L a).pCurvature = ratFuncMapRingHom K L a.pCurvature := by
  have : CharP L (ringChar K) := charP_of_injective_algebraMap' K _
  have h : Function.Semiconj (ratFuncMapRingHom K L) (ratFuncD K) (ratFuncD L) :=
    fun f ↦ (ratFuncD_ratFuncMapRingHom L f).symm
  rw [pCurvature_eq _ (ringChar K), pCurvature_def, map_add, map_pow, h.iterate_right]

/-- Vanishing of the p-curvature is equivalent to the existence of a nonzero rational
solution of `y' + a y = 0`, expressed as a negative logarithmic derivative. -/
theorem pCurvature_eq_zero_iff_exists_neg_ratFuncD_div (a : RatFunc K)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    a.pCurvature = 0 ↔ ∃ y : RatFunc K, y ≠ 0 ∧ a = -(ratFuncD K y) / y := by
  rw [pCurvature_eq a p, ← Derivation.exists_unit_horizontal_iff p (ratFuncD K)
    (ratFuncD_pPow K p) ratFuncD_X]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, u.ne_zero, (eq_div_iff u.ne_zero).mpr (eq_neg_of_add_eq_zero_right hu)⟩
  · rintro ⟨y, hy, ha⟩
    refine ⟨Units.mk0 y hy, ?_⟩
    rw [Units.val_mk0, (eq_div_iff hy).mp ha, add_neg_cancel]

/-- **Simple fraction criterion.** Over any algebraically closed extension, the rational
functions with vanishing p-curvature are exactly the sums of simple fractions with
prime-field residues and no polynomial part. The empty sum includes the zero connection
coefficient. -/
theorem pCurvature_eq_zero_iff_exists_sum (a : RatFunc K) (p : ℕ) [Fact p.Prime] [CharP K p]
    (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] :
    a.pCurvature = 0 ↔ ∃ (s : Finset L) (n : L → ℤ),
      ratFuncMapRingHom K L a = ∑ t ∈ s, (n t : RatFunc L) / (X - C t) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap' K p
  rw [← map_eq_zero_iff (ratFuncMapRingHom K L) (ratFuncMapRingHom K L).injective,
    ← pCurvature_ratFuncMapRingHom, pCurvature_eq_zero_iff_exists_neg_ratFuncD_div _ p]
  constructor
  · rintro ⟨y, hy, h⟩
    let s := y.num.roots.toFinset ∪ y.denom.roots.toFinset
    refine ⟨s, fun t ↦
      (y.denom.rootMultiplicity t : ℤ) - (y.num.rootMultiplicity t : ℤ), ?_⟩
    have e := ratFuncD_div_eq_sum hy (IsAlgClosed.splits _) (IsAlgClosed.splits _) (s := s)
      (fun t ht ↦ Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ht))
      (fun t ht ↦ Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ht))
    rw [h, neg_div, e, ← Finset.sum_neg_distrib]
    simp only [← neg_div, neg_sub, Int.cast_sub, Int.cast_natCast]
  · rintro ⟨s, n, h⟩
    obtain ⟨y, hy, he⟩ := exists_ratFuncD_div_eq_sum s (-n)
    refine ⟨y, hy, ?_⟩
    rw [neg_div, he, h]
    simp only [Pi.neg_apply, Int.cast_neg, neg_div, Finset.sum_neg_distrib, neg_neg]

end RatFunc
