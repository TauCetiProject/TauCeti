/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.ProjectiveFirstBoundary
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Yoneda.Basic

/-!
# The sign of the degree-one arrow cocycle of a free path algebra

The cocycle of a left arrow class and the short exact sequence pushed out along the
arrow projection differ by a sign in the mapping-cone convention.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

open CategoryTheory CategoryTheory.Abelian

universe t u v w

variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

attribute [local instance] integerGradedAlgebra

variable [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))]

/-- The resolution cocycle for an arrow is the negative of the pushout of the
canonical vertex short exact sequence along the corresponding projection. -/
theorem gradedArrowExtClass_eq_neg_extClass_comp_mk₀ {i j : Q}
    [Finite ((l : Q) × (i ⟶ l))] (arr : i ⟶ j) :
    gradedArrowExtClass k arr =
      -((show (ShortComplex.mk (gradedArrowSumToVertexProjective k Q i)
          (gradedVertexProjectiveToSimple k Q i)
          (gradedArrowSumToVertexProjective_comp_gradedVertexProjectiveToSimple k Q i)).ShortExact
        from by
          -- Present the exact sequence with endpoints matching the class and projection.
          simpa only [gradedVertexSimpleResolution_def] using
            shortExact_gradedVertexSimpleResolution k Q i).extClass.comp
        (Ext.mk₀ (arrowSummandProjection k arr)) (add_zero 1)) := by
  let S := ShortComplex.mk (gradedArrowSumToVertexProjective k Q i)
    (gradedVertexProjectiveToSimple k Q i)
    (gradedArrowSumToVertexProjective_comp_gradedVertexProjectiveToSimple k Q i)
  have hS : S.ShortExact := by
    simpa only [gradedVertexSimpleResolution_def] using
      shortExact_gradedVertexSimpleResolution k Q i
  let r := gradedVertexSimpleProjectiveResolution k Q i
  let R := r.toProjectiveResolution
  let a := gradedVertexResolutionFirst k Q i
  let b := (r.toProjectiveResolutionXIso 0).hom ≫
    eqToHom (gradedVertexSimpleProjectiveResolution_termObj_zero k Q i)
  have hab : R.complex.d 1 0 ≫ b = a ≫ S.f := by
    rw [r.toProjectiveResolution_complex_d 0,
      gradedVertexSimpleProjectiveResolution_differential_zero]
    simp [S, a, b, r, gradedVertexResolutionFirst_eq]
  have hb : b ≫ S.g = R.π.f 0 := by
    rw [r.toProjectiveResolution_π_f_zero, gradedVertexSimpleProjectiveResolution_augmentation]
    simp [S, b]
  rw [gradedArrowExtClass_eq_extMk, hS.extClass_eq_neg_extMk R a b hab hb,
    Ext.neg_comp, neg_neg, R.extMk_comp_mk₀]

end TauCeti.PathAlgebra
