/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Commutative formal Lie groups

`FormalLieGroup` bundles the dimension and coordinate series of a commutative
formal group law over a commutative ring. The axioms use `MvPowerSeries.subst`
for composition and `MvPowerSeries.rename` to place the inner laws in the
appropriate variable blocks for associativity.
-/

public section

open MvPowerSeries

namespace TauCeti

/-- A commutative formal Lie group in coordinates over `R`. The two blocks of
variables of each coordinate series represent the two inputs to the group law. -/
structure FormalLieGroup (R : Type*) [CommRing R] where
  /-- The number of coordinates of the formal Lie group. -/
  dimension : ℕ
  /-- The coordinate series of the group law in its two blocks of variables. -/
  law : Fin dimension → MvPowerSeries (Fin dimension ⊕ Fin dimension) R
  /-- The identity `F(0, Y) = Y` in each coordinate. -/
  law_zero_left (i : Fin dimension) :
    (law i).subst (Sum.elim (fun _ ↦ 0) X) = X (R := R) i
  /-- The identity `F(F(X, Y), Z) = F(X, F(Y, Z))` in three blocks of variables. -/
  law_assoc (i : Fin dimension) :
    (law i).subst
        (Sum.elim (fun j ↦ rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (law j))
          (X ∘ Sum.inr ∘ Sum.inr)) =
      (law i).subst (Sum.elim (X ∘ Sum.inl) (fun j ↦ rename Sum.inr (law j)))
  /-- The identity `F(Y, X) = F(X, Y)` in each coordinate. -/
  law_comm (i : Fin dimension) :
    (law i).subst (X ∘ Sum.swap) = law i

attribute [simp] FormalLieGroup.law_zero_left

/-- Each coordinate of a formal Lie group law has zero constant coefficient. -/
@[simp]
theorem FormalLieGroup.law_constantCoeff {R : Type*} [CommRing R] (F : FormalLieGroup R)
    (i : Fin F.dimension) : (F.law i).constantCoeff = 0 := by
  let a := Sum.elim (fun _ : Fin F.dimension ↦ 0) (X (σ := Fin F.dimension) (R := R))
  have ha : HasSubst a := HasSubst.zero.sumElim HasSubst.X
  have ha₀ (j) : (a j).constantCoeff = 0 := by
    cases j <;> simp [a]
  have hnormalized : (F.law i - C (F.law i).constantCoeff).constantCoeff = 0 := by
    simp
  have hunit : (F.law i).subst a = X i := F.law_zero_left i
  have h := constantCoeff_subst_eq_zero ha ha₀ hnormalized
  simpa only [subst_sub ha, hunit, subst_C, map_sub, constantCoeff_X, constantCoeff_C,
    zero_sub, neg_eq_zero] using h

/-- For a commutative formal Lie group `F`, the left unit law also gives
the right unit identity `F(X, 0) = X` in each coordinate. -/
@[simp]
theorem FormalLieGroup.law_zero_right {R : Type*} [CommRing R] (F : FormalLieGroup R)
    (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim X (fun _ ↦ 0)) = X (R := R) i := by
  have hleft :
      HasSubst (Sum.elim (fun _ : Fin F.dimension ↦ 0) (X (σ := Fin F.dimension) (R := R))) :=
    HasSubst.zero.sumElim HasSubst.X
  have hswap : HasSubst (X (R := R) ∘ (Sum.swap : Fin F.dimension ⊕ Fin F.dimension → _)) :=
    HasSubst.X_comp _
  have hfamily :
      (fun j ↦ subst (Sum.elim (fun _ ↦ 0) (X (R := R))) ((X (R := R) ∘ Sum.swap) j)) =
        (Sum.elim X (fun _ ↦ 0) : Fin F.dimension ⊕ Fin F.dimension → _) := by
    funext j
    cases j <;> simp only [Function.comp_apply, subst_X hleft, Sum.swap_inl, Sum.swap_inr,
      Sum.elim_inl, Sum.elim_inr]
  calc
    _ = ((F.law i).subst (X ∘ Sum.swap)).subst (Sum.elim (fun _ ↦ 0) X) := by
      rw [subst_comp_subst_apply hswap hleft, hfamily]
    _ = X i := by rw [F.law_comm, F.law_zero_left]

end TauCeti
