/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.ChangeScalars

/-!
# Universe lifts of graded algebras

A decomposition `𝓜` of an `S`-module `M` transports to one of `ULift M` over `ULift S`: restrict
the scalars of the internal grading along `ULift S → S` (`TauCeti.InternalGrading.restrictScalars`)
and map it along `ULift.moduleEquiv`. Membership is membership of the lowered element.

## Main definitions

* `TauCeti.uliftGrading`: the lifted grading, with its graded-algebra instance
  `TauCeti.uliftGradedAlgebra`.
* `TauCeti.mem_uliftGrading_iff`: membership in the lifted grading.
-/

public section

namespace TauCeti

universe uR uA uLift uι

variable {S : Type uR} {M : Type uA} [CommSemiring S] {ι : Type uι} [DecidableEq ι]

section Module

variable [AddCommMonoid M] [Module S M]

/-- Transport a grading to the lifted carrier over the lifted scalars: restrict the scalars of
its internal grading and map it along `ULift.moduleEquiv`. -/
noncomputable abbrev uliftGrading (𝓜 : ι → Submodule S M) [DirectSum.Decomposition 𝓜] :
    ι → Submodule (ULift.{uLift} S) (ULift.{uLift} M) :=
  (((InternalGrading.ofDecomposition 𝓜).restrictScalars (ULift.{uLift} S)).map
    (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm).piece

/-- Membership in the lifted grading is membership of the underlying element. -/
theorem mem_uliftGrading_iff (𝓜 : ι → Submodule S M) [DirectSum.Decomposition 𝓜]
    (p : ι) (x : ULift.{uLift} M) :
    x ∈ uliftGrading.{uR, uA, uLift} 𝓜 p ↔ x.down ∈ 𝓜 p := by
  rw [uliftGrading, InternalGrading.mem_map_ulift_piece_iff,
    InternalGrading.mem_restrictScalars_piece, InternalGrading.ofDecomposition_piece]

end Module

section Algebra

variable [Semiring M] [Algebra S M] [AddMonoid ι]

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

end Algebra

end TauCeti
