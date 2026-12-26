/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.ULift

/-!
# Universe lifts of graded algebras

The lifted grading `TauCeti.uliftGrading` of a graded algebra is again a graded algebra over the
lifted scalars, with the lifted carrier carrying `ULift.algebra'`.

## Main definitions

* `TauCeti.uliftGradedAlgebra`: the graded-algebra instance on the lifted grading.
-/

public section

namespace TauCeti

universe uR uA uLift uι

variable {S : Type uR} {M : Type uA} [CommSemiring S] {ι : Type uι} [DecidableEq ι]
  [Semiring M] [Algebra S M] [AddMonoid ι]

attribute [local instance] ULift.algebra'

/-- The lifted grading carries the transported graded algebra structure. -/
noncomputable instance uliftGradedAlgebra (𝓜 : ι → Submodule S M) [GradedAlgebra 𝓜] :
    GradedAlgebra (uliftGrading.{uR, uA, uLift} 𝓜) where
  toDecomposition := by
    -- `uliftGrading` is the piece family of this mapped internal grading by definition.
    change DirectSum.Decomposition
      (((InternalGrading.ofDecomposition 𝓜).restrictScalars (ULift.{uLift} S)).map
        (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm).piece
    infer_instance
  one_mem := by
    rw [mem_uliftGrading_iff]
    exact SetLike.GradedOne.one_mem (A := 𝓜)
  mul_mem := by
    intro i j a b ha hb
    rw [mem_uliftGrading_iff] at ha hb ⊢
    exact SetLike.GradedMul.mul_mem ha hb

end TauCeti
