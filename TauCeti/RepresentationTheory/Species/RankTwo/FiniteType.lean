/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Classes
public import TauCeti.RepresentationTheory.Species.RankTwo.Independent
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Right duals of a representation-finite arrow

Let `M` be an `(E,D)`-bimodule finite-dimensional over `E`. A representation
is a map `M ⊗[D] X ⟶ Y` of left `E`-spaces, with both vertex spaces finite-dimensional.

If there are `m` indecomposable classes, the right rank of `M` is strictly less
than `m`. Otherwise the sink simple and the one-relation representations with
source dimensions from one through `m` already give `m + 1` distinct classes.
In particular the right dual defines a tensor functor on finite-dimensional
spaces. Reflection gives it the same number of indecomposable classes, so the
argument applies again. This proves finiteness along the entire right-dual
orbit without assuming a period.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1, p. 233 (necessity).
-/

public section

open CategoryTheory Comma

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}}

/-- Every natural number up to the right rank occurs as a source dimension.
The statement also applies when the right rank is infinite. -/
theorem exists_indecomposable_of_le_rank (h : M.FiniteLeft) {n : ℕ}
    (hn : n ≤ Module.rank M.rightᵐᵒᵖ M.carrier) :
    ∃ X : Comma (M.tensorFunctor h) (𝟭 _), Indecomposable X ∧
      X.dimensionVector.1 = (n : ℤ) := by
  by_cases hz : n = 0
  · subst n
    exact ⟨atSink _ (FGModuleCat.of M.left M.left), indecomposable_atSink,
      by rw [dimensionVector_atSink]; rfl⟩
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hn
  obtain ⟨X, hX, hx⟩ := exists_indecomposable_of_linearIndependent h (Nat.pos_of_ne_zero hz) hv
  exact ⟨X, hX, congrArg Prod.fst hx⟩

/-- The right rank is bounded by the number of nonsink indecomposable classes.
Using cardinal rank here avoids assuming right finiteness. -/
theorem rank_right_lt_card_indecomposable (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) :
    Module.rank M.rightᵐᵒᵖ M.carrier < (Nat.card (M.IndecomposableClasses h) : Cardinal) := by
  by_contra! hle
  let m := Nat.card (M.IndecomposableClasses h)
  let P : ObjectProperty (Comma (M.tensorFunctor h) (𝟭 _)) := Indecomposable
  have hex (i : Fin (m + 1)) : ∃ X : P.FullSubcategory, X.obj.dimensionVector.1 = (i.val : ℤ) := by
    obtain ⟨X, hX, hi⟩ := exists_indecomposable_of_le_rank h
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans hle)
    exact ⟨⟨X, hX⟩, hi⟩
  choose X hx using hex
  have hinj : Function.Injective (fun i ↦ toSkeleton (X i)) := by
    intro i j hij
    obtain ⟨e⟩ := (P.toSkeleton_eq_toSkeleton_iff_nonempty_iso (X i).property
      (X j).property).mp hij
    have he := (hx i).symm.trans ((congrArg Prod.fst (dimensionVector_eq_of_iso e)).trans (hx j))
    exact Fin.ext (Int.ofNat_inj.mp he)
  have hc : m + 1 ≤ m := by
    simpa only [Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin] using
      Nat.card_le_card_of_injective _ hinj
  exact Nat.not_succ_le_self m hc

/-- In finite type the number of indecomposable classes is positive, since it includes
the sink simple even when the arrow vanishes. -/
theorem card_indecomposable_pos (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) : 0 < Nat.card (M.IndecomposableClasses h) := by
  have : Nonempty (M.IndecomposableClasses h) := ⟨toSkeleton ⟨_, indecomposable_atSink⟩⟩
  exact Nat.card_pos

/-- A representation-finite left-finite arrow is finite on the right. -/
theorem finiteRight_of_finite_indecomposable (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) : M.FiniteRight :=
  M.finiteRight_def.mpr (Module.finite_of_rank_lt_nat (rank_right_lt_card_indecomposable h hf))

/-- Representation finiteness is invariant under a single right dual. -/
theorem finite_indecomposable_rightDual_iff (h : M.FiniteLeft) (hr : M.FiniteRight) :
    Finite (M.rightDual.IndecomposableClasses (M.finiteLeft_rightDual_iff.mpr hr)) ↔
      Finite (M.IndecomposableClasses h) :=
  Equiv.finite_iff (rightDualIndecomposableEquiv h hr).symm

/-- Both dimensions are finite throughout the right-dual orbit. -/
theorem finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) (k : ℕ) :
    (rightDual^[k] M).FiniteLeft ∧ (rightDual^[k] M).FiniteRight := by
  induction k generalizing M with
  | zero => exact ⟨h, finiteRight_of_finite_indecomposable h hf⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hr := finiteRight_of_finite_indecomposable h hf
    exact ih _ ((finite_indecomposable_rightDual_iff h hr).mpr hf)

/-- Iterating reflection identifies indecomposable classes throughout the right-dual orbit. -/
noncomputable def rightDualIterateIndecomposableEquiv (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) (k : ℕ)
    (hk : (rightDual^[k] M).FiniteLeft :=
      (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1) :
    M.IndecomposableClasses h ≃ (rightDual^[k] M).IndecomposableClasses hk := by
  induction k with
  | zero => exact Equiv.refl _
  | succ k ih =>
    have hfin := finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k
    exact (ih hfin.1).trans (rightDualIndecomposableEquiv hfin.1 hfin.2)

/-- At zero iterations the identification of classes is the identity. -/
@[simp]
theorem rightDualIterateIndecomposableEquiv_zero (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) :
    rightDualIterateIndecomposableEquiv h hf 0 = Equiv.refl _ := by rfl

/-- The next step reflects the classes at the last arrow of the current orbit segment. -/
theorem rightDualIterateIndecomposableEquiv_succ (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) (k : ℕ)
    (hk : (rightDual^[k + 1] M).FiniteLeft) :
    rightDualIterateIndecomposableEquiv h hf (k + 1) hk =
      (rightDualIterateIndecomposableEquiv h hf k).trans
        (rightDualIndecomposableEquiv
          (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1
          (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).2) := by
  rfl

/-- On a class, the successor step applies one reflection to the preceding image. -/
theorem rightDualIterateIndecomposableEquiv_succ_apply (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) (k : ℕ)
    (hk : (rightDual^[k + 1] M).FiniteLeft) (x : M.IndecomposableClasses h) :
    rightDualIterateIndecomposableEquiv h hf (k + 1) hk x =
      rightDualIndecomposableEquiv
        (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1
        (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).2
        (rightDualIterateIndecomposableEquiv h hf k
          (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1 x) := by
  rw [rightDualIterateIndecomposableEquiv_succ]
  rfl

/-- The number of indecomposable classes stays constant along the right-dual orbit. -/
theorem card_indecomposable_rightDualIterate (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) (k : ℕ) (hk : (rightDual^[k] M).FiniteLeft) :
    Nat.card ((rightDual^[k] M).IndecomposableClasses hk) =
      Nat.card (M.IndecomposableClasses h) :=
  (Nat.card_congr (rightDualIterateIndecomposableEquiv h hf k hk)).symm

end TauCeti.Species.Arrow
