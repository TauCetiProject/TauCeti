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
`a = -y'/y` for a nonzero rational function over the coefficient domain. Over an
algebraically closed extension this amounts to a partial fraction expansion with simple poles,
zero polynomial part and residues in the prime field. We express prime-field residues
as integer casts, so the criterion also gives the exponents for a product of linear factors.

This is the rational function criterion of Bostan, Caruso and Roques, *Algebraic solutions
of linear differential equations: an arithmetic approach* (2024), Proposition 3.3 and
Remark 3.13, extended from prime fields to integral domains of prime characteristic.
The descent step uses `Derivation.exists_unit_horizontal_iff` over the rational function field.
-/

public section

namespace RatFunc

open TauCeti (ratFuncD ratFuncMapRingHom ratFuncD_ratFuncMapRingHom ratFuncD_pPow ratFuncD_X)

variable {K : Type*} [CommRing K] [IsDomain K]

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

/-- In positive characteristic, the rank-one p-curvature of `0` is `0`. -/
theorem pCurvature_zero (p : ℕ) [CharP K p] (hp : p ≠ 0) :
    (0 : RatFunc K).pCurvature = 0 := by
  rw [pCurvature_eq _ p, zero_pow hp, Function.iterate_fixed (map_zero (ratFuncD K)), add_zero]

/-- In characteristic `p > 1`, the rank-one p-curvature of a constant `C c` is `C (c ^ p)`. -/
theorem pCurvature_C (c : K) (p : ℕ) [CharP K p] (hp : 1 < p) :
    (C c).pCurvature = C (c ^ p) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hp)
  rw [pCurvature_eq _ p, hk, Function.iterate_succ_apply, ← algebraMap_eq_C,
    Derivation.map_algebraMap, Function.iterate_fixed (map_zero (ratFuncD K)), add_zero, map_pow]

/-- Extending the coefficient domain commutes with rank-one p-curvature. -/
@[simp]
theorem pCurvature_ratFuncMapRingHom (L : Type*) [CommRing L] [IsDomain L]
    [Algebra K L] [FaithfulSMul K L] (a : RatFunc K) :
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
  have : CharP (RatFunc K) p := charP_of_injective_ringHom C_injective p
  rw [pCurvature_eq a p, ← Derivation.exists_unit_horizontal_iff p (ratFuncD K)
    (ratFuncD_pPow K p) ratFuncD_X]
  rw [← Units.exists_iff_ne_zero (p := fun y : RatFunc K ↦ a = -(ratFuncD K y) / y)]
  refine exists_congr fun u ↦ ?_
  rw [eq_div_iff u.ne_zero, eq_neg_iff_add_eq_zero, add_comm]

/-- **Simple fraction criterion.** Over any algebraically closed extension, the rational
functions with vanishing p-curvature are exactly the sums of simple fractions with
prime-field residues and no polynomial part. The empty sum includes the zero connection
coefficient. -/
theorem pCurvature_eq_zero_iff_exists_sum (a : RatFunc K) (p : ℕ) [Fact p.Prime] [CharP K p]
    (L : Type*) [Field L] [Algebra K L] [FaithfulSMul K L] [IsAlgClosed L] :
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
    have e := y.ratFuncD_div_eq_sum hy (IsAlgClosed.splits _) (IsAlgClosed.splits _) (s := s)
      (fun t ht ↦ Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ht))
      (fun t ht ↦ Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ht))
    rw [h, neg_div, e, ← Finset.sum_neg_distrib]
    simp only [← neg_div, neg_sub, Int.cast_sub, Int.cast_natCast]
  · rintro ⟨s, n, h⟩
    obtain ⟨y, hy, he⟩ := s.exists_ratFuncD_div_eq_sum (-n)
    refine ⟨y, hy, ?_⟩
    rw [neg_div, he, h]
    simp only [Pi.neg_apply, Int.cast_neg, neg_div, Finset.sum_neg_distrib, neg_neg]

end RatFunc
