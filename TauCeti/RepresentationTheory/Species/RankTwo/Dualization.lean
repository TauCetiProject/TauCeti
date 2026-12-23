/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.FiniteDualization
public import TauCeti.RepresentationTheory.Species.RankTwo.FiniteType
public import TauCeti.RepresentationTheory.Species.RankTwo.LeftRank
import TauCeti.CategoryTheory.Preadditive.Indecomposable.Skeleton

/-!
# Finite dualization in finite representation type

For a left-finite arrow, count indecomposable dimension vectors to see that the left
dual is again left finite. Its right dual is the original arrow up to evaluation.
Thus the reflection bijection of `rightDualIndecomposableEquiv` applied to the left
dual transports finite representation type backwards. Iterating and combining with
the right-dual result of `RankTwo.FiniteType` gives finite dualization.

This proves the finite dualization part of Dowbor, Ringel and Simson, *Hereditary
artinian rings of finite representation type*, LNM 832 (1980), Proposition 1, p. 233.
No periodicity of the bimodule or its dimensions is assumed.
-/

public section

namespace TauCeti.Species.Arrow

universe u

variable {M : Arrow.{u}}

attribute [local instance 100] OppositeDual.homModule

/-- If there are `m` indecomposable classes, the left dual has left dimension
at most `m - 2`. The two additional classes are the vertex simples. -/
theorem finrank_leftDual_add_two_le_card_indecomposable (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) :
    Module.finrank M.leftDual.left M.leftDual.carrier + 2 ≤
      Nat.card (M.IndecomposableClasses h) := by
  have hv := finite_indecomposableVectors (F := M.tensorFunctor h) hf
  exact (add_two_le_ncard_indecomposableVectors_of_le_rank_leftDual h hv
    (Cardinal.natCast_toNat_le _)).trans (ncard_indecomposableVectors_le_card hf)

/-- When both tensor functors are defined, finite representation type is
invariant under a single left dual. -/
theorem finite_indecomposable_leftDual_iff (h : M.FiniteLeft) (hl : M.leftDual.FiniteLeft) :
    Finite (M.leftDual.IndecomposableClasses hl) ↔ Finite (M.IndecomposableClasses h) := by
  rw [← finite_indecomposable_rightDual_iff hl (M.finiteRight_leftDual_iff.mpr h)]
  let e := CategoryTheory.Comma.mapLeftIso (CategoryTheory.Functor.id _) (leftRightTensorIso h)
  exact Equiv.finite_iff e.indecomposableSkeletonEquiv.symm

/-- Every iterated left dual is left finite and of finite representation type. -/
theorem finiteLeft_and_finite_indecomposable_leftDualIterate_of_finite_indecomposable
    (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) (k : ℕ) :
    ∃ hk : (leftDual^[k] M).FiniteLeft, Finite ((leftDual^[k] M).IndecomposableClasses hk) := by
  induction k generalizing M with
  | zero => exact ⟨h, hf⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hl := finiteLeft_leftDual_of_finite_indecomposableVectors h
      (finite_indecomposableVectors hf)
    exact ih hl ((finite_indecomposable_leftDual_iff h hl).mpr hf)

/-- Finite representation type forces both dimensions to be finite at every
step of dualization in either direction. -/
theorem hasFiniteDualization_of_finite_indecomposable (h : M.FiniteLeft)
    (hf : Finite (M.IndecomposableClasses h)) : M.HasFiniteDualization := by
  refine HasFiniteDualization.intro ?_
    (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf)
  intro k
  obtain ⟨hk, hfk⟩ :=
    finiteLeft_and_finite_indecomposable_leftDualIterate_of_finite_indecomposable h hf k
  exact ⟨hk, finiteRight_of_finite_indecomposable hk hfk⟩

end TauCeti.Species.Arrow
