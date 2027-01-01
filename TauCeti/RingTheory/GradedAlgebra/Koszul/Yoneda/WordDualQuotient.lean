/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Faces
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Strand

/-!
# Presenting diagonal right Ext by full-word functionals

Assume the degree-zero ring is semisimple. Restricting full-word functionals to the quadratic
strand has kernel the pullbacks along the tuple of adjacent multiplication maps. For any
initial coefficient module, the quotient of these functionals by the pullbacks is the right
dual of the strand. For the head of a right Koszul algebra this computes diagonal self-Ext
in positive length.
This computation needs no choice of dual bases or finiteness of the letter module.

Adapted from the unpublished KoszulStrandQuotient by The Tau Ceti contributors.
For the comparison with the quadratic dual see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, §2.10.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.InternalGrading.RightInduced

open scoped DegreeZeroRight

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0

variable [IsSemisimpleRing (G.piece 0)]
variable (h : G.IsRightKoszul) [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]

local notation "H" => G.rightAugmentationModule
local notation "B₀" => headCoefficient G

/-- Positive diagonal right self-Ext as the full-word dual modulo dual faces. -/
def wordDualQuotientEquivExt (n : ℕ) :
    wordDualQuotient G B₀ n ≃ₗ[k] Ext.{w} H ((H).shiftObj (n + 1 : ℕ)) (n + 1) :=
  (wordDualQuotientEquivStrandDual G B₀ n).trans (strandDualEquivExt G h (n + 1))

/-- The class of a representative is computed by restriction along the syzygy inclusion. -/
theorem wordDualQuotientEquivExt_mk (n : ℕ)
    (f : (word G B₀ (n + 1)).space →ₗ[S₀ᵐᵒᵖ] S₀) :
    wordDualQuotientEquivExt G h n (Submodule.Quotient.mk f) =
      dualEquivExt G h (n + 1) (f.comp (wordInclusion G h (n + 1))) := by
  rw [wordDualQuotientEquivExt, LinearEquiv.trans_apply, strandDualEquivExt_apply]
  apply congrArg (dualEquivExt G h (n + 1))
  ext x
  simp

end TauCeti.InternalGrading.RightInduced
