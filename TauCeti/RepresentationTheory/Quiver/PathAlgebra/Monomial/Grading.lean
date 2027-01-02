/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic
import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# Path-length homogeneity of monomial ideals

A monomial ideal is the linear span of the basis paths it contains.
Each of these paths is homogeneous of degree equal to its length.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w
attribute [local instance] integerGradedAlgebra

/-- A monomial ideal is homogeneous for the integer path-length grading. -/
theorem IsMonomialIdeal.isHomogeneous {k : Type w} {Q : Type u} [CommSemiring k]
    [Quiver.{v} Q] [Finite Q] {I : Ideal (pathAlgebra k Q)} (h : IsMonomialIdeal I) :
    I.IsHomogeneous (integerGrade k Q) := by
  have he : I.restrictScalars k =
      Submodule.span k (pathAlgebraBasis k Q '' {p | ofPath p ∈ I}) := by
    ext x
    rw [Submodule.restrictScalars_mem, h.mem_iff, Module.Basis.mem_span_image]
    simp [Set.subset_def, Finsupp.mem_support_iff]
  suffices hi : DirectSum.SetLike.IsHomogeneous (integerGrade k Q) (I.restrictScalars k) from
    fun i _ hx => hi i hx
  rw [he, coe_pathAlgebraBasis]
  apply (InternalGrading.isHomogeneous_ofDecomposition_piece_iff _ _).mp
  apply InternalGrading.isHomogeneous_span
  rintro _ ⟨p, _, rfl⟩
  refine ⟨(p.2.2.length : ℤ), ?_⟩
  rw [InternalGrading.ofDecomposition_piece, integerGrade_ofNat]
  exact ofPath_mem_grade p

end TauCeti.PathAlgebra
