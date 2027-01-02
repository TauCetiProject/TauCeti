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
# Homogeneity of monomial ideals for arrow weights

A monomial ideal is the linear span of the basis paths it contains.
Each of these paths is homogeneous for an arbitrary additive weight on arrows
and for the integer path-length grading.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w
variable {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} {M : Type*}

/-- A monomial ideal is homogeneous if each basis path it contains is homogeneous. -/
theorem IsMonomialIdeal.isHomogeneous_of_isHomogeneousElem_ofPath [AddMonoid M] [DecidableEq M]
    (h : IsMonomialIdeal I)
    (𝒜 : M → Submodule k (pathAlgebra k Q)) [GradedAlgebra 𝒜]
    (hp : ∀ p : Quiver.TotalPath Q, ofPath p ∈ I → SetLike.IsHomogeneousElem 𝒜 (ofPath p)) :
    I.IsHomogeneous 𝒜 := by
  have he : I.restrictScalars k =
      Submodule.span k (pathAlgebraBasis k Q '' {p | ofPath p ∈ I}) := by
    ext x
    rw [Submodule.restrictScalars_mem, h.mem_iff, Module.Basis.mem_span_image]
    simp [Set.subset_def, Finsupp.mem_support_iff]
  suffices hi : DirectSum.SetLike.IsHomogeneous 𝒜 (I.restrictScalars k) from
    fun i _ hx => hi i hx
  rw [he, coe_pathAlgebraBasis]
  apply (InternalGrading.isHomogeneous_ofDecomposition_piece_iff _ _).mp
  apply InternalGrading.isHomogeneous_span
  rintro _ ⟨p, hm, rfl⟩
  obtain ⟨d, hd⟩ := hp p hm
  exact ⟨d, by rw [InternalGrading.ofDecomposition_piece]; exact hd⟩

/-- A monomial ideal is homogeneous for the grading by any additive arrow weight. -/
theorem IsMonomialIdeal.isHomogeneous_gradeBy [AddCommMonoid M] [DecidableEq M]
    (h : IsMonomialIdeal I) (wt : ∀ {a b : Q}, (a ⟶ b) → M) :
    I.IsHomogeneous (gradeBy k wt) :=
  h.isHomogeneous_of_isHomogeneousElem_ofPath _ fun p _ => ⟨_, ofPath_mem_gradeBy wt p⟩

attribute [local instance] integerGradedAlgebra

/-- A monomial ideal is homogeneous for the integer path-length grading. -/
theorem IsMonomialIdeal.isHomogeneous (h : IsMonomialIdeal I) :
    I.IsHomogeneous (integerGrade k Q) := by
  apply h.isHomogeneous_of_isHomogeneousElem_ofPath
  intro p _
  refine ⟨(p.2.2.length : ℤ), ?_⟩
  rw [integerGrade_ofNat]
  exact ofPath_mem_grade p

end TauCeti.PathAlgebra
