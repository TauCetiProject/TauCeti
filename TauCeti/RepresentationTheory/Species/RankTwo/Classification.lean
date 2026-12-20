/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Adjunction
public import TauCeti.RepresentationTheory.Species.RankTwo.Certificate
public import TauCeti.RepresentationTheory.Species.Reconstruction

/-!
# Rank-two classification from a dimension sequence

For left modules the coefficients are the left dimensions of the successive
right duals. A list of length `m` uses only `m - 1` adjunctions. In particular
the last bimodule only needs to be finite on the left. A certificate in the
right-module convention on the opposite arrow supplies these hypotheses.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1, p. 233 (sufficiency).
-/

public section

open CategoryTheory TauCeti.DimensionSequence

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}} {l : List ℕ}

/-- A finite initial segment of the right-dual orbit gives a sequence of
adjoint tensor functors. No periodicity or terminal adjunction is required. -/
-- The explicit type at index zero lets instance search see the original arrow.
theorem isReflectionSequence_tensorFunctor (hl : 0 < l.length)
    (hd : ∀ i, ∀ hi : i < l.length, (rightDual^[i] M).FiniteLeft ∧
      l[i] = Module.finrank (rightDual^[i] M).left (rightDual^[i] M).carrier) :
    IsReflectionSequence (M.tensorFunctor (show M.FiniteLeft from (hd 0 hl).1)) l := by
  induction l generalizing M with
  | nil => simp at hl
  | cons a l ih =>
    have h : M.FiniteLeft := (hd 0 hl).1
    have rank (X : FGModuleCat.{u} M.right) :
        Module.finrank M.left ((M.tensorFunctor h).obj X) = a * Module.finrank M.right X := by
      -- At index zero the iterate is definitionally the initial arrow.
      rw [M.finrank_tensorFunctor_obj, show a = Module.finrank M.left M.carrier from (hd 0 hl).2]
    cases l with
    | nil => exact .single rank
    | cons b l =>
      have hr : M.FiniteRight := M.finiteLeft_rightDual_iff.mp (hd 1 (by simp)).1
      have add (N : Arrow.{u}) (hn : N.FiniteLeft) : (N.tensorFunctor hn).Additive :=
        inferInstance
      refine @IsReflectionSequence.cons M.right M.left _ _ _ _ _
        (add M.rightDual (M.finiteLeft_rightDual_iff.mpr hr))
        _ _ rank (M.tensorAdjunction h hr) (ih (M := M.rightDual) (by simp) ?_)
      intro i hi
      have hi' := hd (i + 1) (Nat.succ_lt_succ hi)
      rw [Function.iterate_succ_apply, List.getElem_cons_succ] at hi'
      exact hi'

namespace IsRankTwoCertificate

/-- Left finiteness of the original bimodule in the left-module convention. -/
theorem finiteLeft_of_op (c : M.op.IsRankTwoCertificate l) : M.FiniteLeft :=
  M.finiteRight_op_iff.mp c.hasFiniteDualization.finiteRight

/-- The list in a certificate is read in its given order at successive sinks. -/
theorem isReflectionSequence (c : M.op.IsRankTwoCertificate l) :
    IsReflectionSequence (M.tensorFunctor c.finiteLeft_of_op) l :=
  isReflectionSequence_tensorFunctor c.isDimensionSequence.length_pos
    ((isRankTwoCertificate_op_iff M l).mp c).2.2

variable (c : M.op.IsRankTwoCertificate l)

local notation "Rep" => Comma (M.tensorFunctor c.finiteLeft_of_op) (𝟭 _)

/-- The dimension-vector classification of representations of the arrow. -/
noncomputable def branchEquiv :
    Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := Rep))) ≃
      ↥(branchSystem l) :=
  c.isReflectionSequence.branchEquiv c.isDimensionSequence

/-- Each class maps to its dimension vector in source–sink order. -/
@[simp]
theorem branchEquiv_apply (X : ObjectProperty.FullSubcategory (Indecomposable (C := Rep))) :
    (c.branchEquiv (toSkeleton X)).val = X.obj.dimensionVector :=
  c.isReflectionSequence.branchEquiv_apply c.isDimensionSequence X

/-- A rank-two certificate implies finite representation type. -/
theorem finite_indecomposable :
    Finite (Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := Rep)))) :=
  Finite.of_equiv _ c.branchEquiv.symm

/-- The number of classes is the length of the certificate, even if the
bimodule has a shorter semilinear period. -/
theorem card_indecomposable :
    Nat.card (Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := Rep)))) =
      l.length :=
  c.isReflectionSequence.card_indecomposable c.isDimensionSequence

end IsRankTwoCertificate

end TauCeti.Species.Arrow
