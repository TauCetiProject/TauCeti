/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwoCertificate
public import TauCeti.RepresentationTheory.Species.Reconstruction
public import TauCeti.RepresentationTheory.Species.Tensor
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Rank-two classification from a sequence of tensor adjunctions

For left modules the DRS certificate is applied to the opposite bimodule.
Its coefficients are therefore the left dimensions of successive right duals.
Provided their tensor functors are successively left adjoint, the dimension
vector classifies indecomposables, with exactly one class per branch.

Only a finite initial segment is used. The semilinear period is part of the DRS
certificate, but is unnecessary once that segment of adjunctions and dimensions
is known. The construction of the tensor adjunctions is separate.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1, p. 233.
-/

public section

open CategoryTheory FGModuleCat TauCeti.DimensionSequence

namespace TauCeti.Species.Arrow

variable {M : Arrow} {l : List ℕ}

/-- A finite list of left dimensions of right duals gives a reflection sequence
when the corresponding tensor adjunctions are supplied. No dual beyond the
last entry has to be finite. -/
theorem isReflectionSequence_tensorFunctor
    (hl : 0 < l.length)
    (hd : ∀ i (hi : i < l.length), (rightDual^[i] M).FiniteLeft ∧
      l[i] = Module.finrank (rightDual^[i] M).left (rightDual^[i] M).carrier)
    (adj : ∀ i, i + 1 < l.length → ∀ (h : (rightDual^[i] M).FiniteLeft)
      (h' : (rightDual^[i] M).rightDual.FiniteLeft),
      Nonempty ((rightDual^[i] M).rightDual.tensorFunctor h' ⊣
        (rightDual^[i] M).tensorFunctor h)) :
    IsReflectionSequence (M.tensorFunctor (by simpa using (hd 0 hl).1)) l := by
  induction l generalizing M with
  | nil => simp at hl
  | cons a l ih =>
    have hM : M.FiniteLeft := (hd 0 hl).1
    have ha : a = Module.finrank M.left M.carrier := (hd 0 hl).2
    have hr (X : FGModuleCat M.right) :
        Module.finrank M.left ((M.tensorFunctor hM).obj X) = a * Module.finrank M.right X := by
      rw [ha, finrank_tensorFunctor_obj]
    by_cases hn : 0 < l.length
    · have h' : M.rightDual.FiniteLeft := (hd 1 (Nat.succ_lt_succ hn)).1
      obtain ⟨e⟩ : Nonempty (M.rightDual.tensorFunctor h' ⊣ M.tensorFunctor hM) :=
        adj 0 (Nat.succ_lt_succ hn) hM h'
      have := e.left_adjoint_additive
      refine .cons hr e (ih hn ?_ ?_)
      · intro i hi
        exact hd (i + 1) (Nat.succ_lt_succ hi)
      · intro i hi
        exact adj (i + 1) (Nat.succ_lt_succ hi)
    · obtain rfl : l = [] := by simpa using hn
      exact .single hr

/-- A rank-two certificate and the tensor adjunctions along its proper prefixes
supply the hypotheses of `FGModuleCat.IsReflectionSequence.branchEquiv`. -/
theorem IsRankTwoCertificate.isReflectionSequence (hc : M.op.IsRankTwoCertificate l)
    (adj : ∀ i, i + 1 < l.length → ∀ (h : (rightDual^[i] M).FiniteLeft)
      (h' : (rightDual^[i] M).rightDual.FiniteLeft),
      Nonempty ((rightDual^[i] M).rightDual.tensorFunctor h' ⊣
        (rightDual^[i] M).tensorFunctor h)) :
    IsReflectionSequence (M.tensorFunctor
      (M.hasFiniteDualization_op_iff.mp hc.hasFiniteDualization).finiteLeft) l :=
  isReflectionSequence_tensorFunctor hc.isDimensionSequence.length_pos
    ((isRankTwoCertificate_op_iff M l).mp hc).2.2 adj

end TauCeti.Species.Arrow
