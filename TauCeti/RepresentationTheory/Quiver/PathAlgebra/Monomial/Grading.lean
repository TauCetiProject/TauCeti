/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic

/-!
# Homogeneity of monomial ideals for arrow weights

A monomial ideal is generated as an ideal by the basis paths it contains.
Each of these paths is homogeneous for an arbitrary additive weight on arrows
and for the integer path-length grading.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w
variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q] {M : Type*}

section
variable [Semiring k] {I : Ideal (pathAlgebra k Q)}

/-- A monomial ideal is homogeneous if each basis path it contains is homogeneous. -/
theorem IsMonomialIdeal.isHomogeneous_of_isHomogeneousElem_ofPath [AddMonoid M] [DecidableEq M]
    {σ : Type*} [SetLike σ (pathAlgebra k Q)] [AddSubmonoidClass σ (pathAlgebra k Q)]
    (h : IsMonomialIdeal I) (𝒜 : M → σ) [GradedRing 𝒜]
    (hp : ∀ p : Quiver.TotalPath Q, ofPath p ∈ I → SetLike.IsHomogeneousElem 𝒜 (ofPath p)) :
    I.IsHomogeneous 𝒜 := by
  rw [h.eq_span_zeroPaths]
  apply Ideal.homogeneous_span
  intro x hx
  obtain ⟨hm, p, rfl⟩ := mem_zeroPaths_iff.mp hx
  exact hp p hm

end

variable [CommSemiring k] {I : Ideal (pathAlgebra k Q)}

/-- A monomial ideal is homogeneous for the grading by any additive arrow weight. -/
theorem IsMonomialIdeal.isHomogeneous_gradeBy [AddCommMonoid M] [DecidableEq M]
    (h : IsMonomialIdeal I) (wt : ∀ {a b : Q}, (a ⟶ b) → M) :
    I.IsHomogeneous (gradeBy k wt) :=
  h.isHomogeneous_of_isHomogeneousElem_ofPath _ fun p _ => ⟨_, ofPath_mem_gradeBy wt p⟩

attribute [local instance] integerGradedAlgebra

/-- A monomial ideal is homogeneous for the integer path-length grading. -/
theorem IsMonomialIdeal.isHomogeneous_integerGrade (h : IsMonomialIdeal I) :
    I.IsHomogeneous (integerGrade k Q) := by
  apply h.isHomogeneous_of_isHomogeneousElem_ofPath
  intro p _
  refine ⟨(p.2.2.length : ℤ), ?_⟩
  rw [integerGrade_ofNat]
  exact ofPath_mem_grade p

end TauCeti.PathAlgebra
