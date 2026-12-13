/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.GradedSimple

/-!
# Graded Yoneda classes of arrows in a path algebra

The first-arrow resolution sends the projection onto the summand for an arrow `i ⟶ j`,
followed by the shifted vertex quotient, to an extension from `Sᵢ` to `Sⱼ{1}`, where `Sᵢ`
is the vertex head (simple over a field). This class is nonzero over a nontrivial coefficient
ring. The product for consecutive arrows vanishes because the source vertex head has
projective dimension at most one. Graded composition shifts the class of the second arrow by
one.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

open CategoryTheory CategoryTheory.Abelian

universe t u v w

variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

attribute [local instance] integerGradedAlgebra

/-- Projection onto the summand of the specified arrow, followed by the shifted vertex quotient. -/
def arrowSummandProjection {i j : Q} (a : i ⟶ j) :
    gradedArrowSum k Q i ⟶ (gradedVertexSimple k Q j).shiftObj 1 :=
  let projection : gradedArrowSum k Q i ⟶ gradedArrowSummand k Q i ⟨j, a⟩ :=
    GradedModuleCat.ofHom
      (DirectSum.component (pathAlgebra k Q) _ (fun b => gradedArrowSummand k Q i b) ⟨j, a⟩) <|
      LinearMap.isHomogeneous_def.2 fun _ _ hx => by
        rw [add_zero, ← DirectSum.apply_eq_component]
        exact (GradedModuleCat.mem_coproductCofan_pt_piece_iff (gradedArrowSummand k Q i)).mp hx
          ⟨j, a⟩
  projection ≫ (GradedModuleCat.shiftFunctor 1).map (gradedVertexProjectiveToSimple k Q j)

/-- The projection followed by the vertex quotient applies the quotient map to the arrow
coordinate. -/
@[simp]
theorem arrowSummandProjection_hom_apply {i j : Q} (a : i ⟶ j) (x : gradedArrowSum k Q i) :
    (arrowSummandProjection k a).hom x = (gradedVertexProjectiveToSimple k Q j).hom (x ⟨j, a⟩) := by
  simp only [arrowSummandProjection, GradedModuleCat.hom_comp, LinearMap.comp_apply,
    GradedModuleCat.hom_shiftFunctor_map, ← DirectSum.apply_eq_component]

/-- On the summand indexed by the chosen arrow, the projection is the shifted vertex quotient. -/
theorem arrowSummandProjection_hom_apply_of {i j : Q} [DecidableEq ((l : Q) × (i ⟶ l))]
    (a : i ⟶ j) (x : gradedArrowSummand k Q i ⟨j, a⟩) :
    (arrowSummandProjection k a).hom
      (DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨j, a⟩ x) =
        (gradedVertexProjectiveToSimple k Q j).hom x := by
  rw [arrowSummandProjection_hom_apply, DirectSum.of_eq_same]

/-- Every element of the shifted vertex head is the image of an element of the arrow summand. -/
theorem arrowSummandProjection_surjective {i j : Q} (a : i ⟶ j) :
    Function.Surjective (arrowSummandProjection k a).hom := by
  classical
  intro y
  obtain ⟨x, hx⟩ := (GradedModuleCat.epi_iff_surjective
    (gradedVertexProjectiveToSimple k Q j)).mp inferInstance y
  exact ⟨DirectSum.of (fun b => (gradedArrowSummand k Q i b : Type (max u v w))) ⟨j, a⟩ x,
    (arrowSummandProjection_hom_apply_of k a x).trans hx⟩

/-- The arrow projection on the first resolution term is a cocycle. -/
theorem d_comp_gradedVertexResolutionFirst_comp_arrowSummandProjection {i j : Q}
    [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    (gradedVertexSimpleProjectiveResolution k Q i).toProjectiveResolution.complex.d 2 1 ≫
      (gradedVertexResolutionFirst k Q i ≫ arrowSummandProjection k a) = 0 := by
  rw [GradedProjectiveResolution.toProjectiveResolution_complex_d,
    gradedVertexSimpleProjectiveResolution_differential_succ]
  simp

variable [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))]

/-- The degree-one class extracted from the first-arrow resolution by projecting onto
the shifted summand corresponding to `a` and then taking its head. -/
def gradedArrowExtClass {i j : Q} [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    Ext.{t} (gradedVertexSimple k Q i) ((gradedVertexSimple k Q j).shiftObj 1) 1 :=
  (gradedVertexSimpleProjectiveResolution k Q i).toProjectiveResolution.extMk
    (gradedVertexResolutionFirst k Q i ≫ arrowSummandProjection k a) 2 rfl
    (d_comp_gradedVertexResolutionFirst_comp_arrowSummandProjection k a)

/-- The arrow class is represented by the arrow projection on the first resolution term. -/
theorem gradedArrowExtClass_eq_extMk {i j : Q} [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    gradedArrowExtClass k a =
      (gradedVertexSimpleProjectiveResolution k Q i).toProjectiveResolution.extMk
        (gradedVertexResolutionFirst k Q i ≫ arrowSummandProjection k a) 2 rfl
        (d_comp_gradedVertexResolutionFirst_comp_arrowSummandProjection k a) :=
  (rfl)

/-- An arrow determines a nonzero homogeneous Yoneda class over a nontrivial coefficient ring. -/
theorem gradedArrowExtClass_ne_zero [Nontrivial k] {i j : Q}
    [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    gradedArrowExtClass k a ≠ 0 := by
  intro h
  have hconc (p : ℤ) (hp : p ≠ 0) : (gradedVertexSimple k Q j).grading.piece p = ⊥ := by
    rw [gradedVertexSimple_def]
    exact gradedPositiveMulQuotient_piece_eq_bot (fun _ h => integerGrade_eq_bot_of_neg k Q h)
      (vertexIdempotent_mul_self j) (vertexIdempotent_mem_integerGrade_zero k Q j) hp
  let l := isLinear_gradedVertexSimpleProjectiveResolution k Q i
  let f := eqToHom (gradedVertexSimpleProjectiveResolution_termObj_one k Q i)
  have hf : l.extLinearEquivShiftObj hconc 0 (f ≫ arrowSummandProjection k a) =
      gradedArrowExtClass k a := by
    simp only [l.extLinearEquivShiftObj_apply, gradedArrowExtClass_eq_extMk,
      gradedVertexResolutionFirst_def, f, Category.assoc]
  have hcomp := (l.extLinearEquivShiftObj hconc 0).map_eq_zero_iff.mp (hf.trans h)
  have hc : arrowSummandProjection k a = 0 := by
    apply (cancel_epi f).1
    simpa only [Limits.comp_zero] using hcomp
  obtain ⟨y, hy⟩ := exists_ne (0 : gradedVertexSimple k Q j)
  obtain ⟨x, hx⟩ := arrowSummandProjection_surjective k a y
  exact hy (by simpa only [hc, GradedModuleCat.hom_zero, LinearMap.zero_apply] using hx.symm)

/-- In the full path algebra the Yoneda product for `i ⟶ j ⟶ l` is zero. In composition order
the factor for `a` is applied first and the factor for `b` is shifted to start at `Sⱼ{1}`. -/
theorem gradedArrowExtClass_comp_mapExactFunctor_eq_zero {i j l : Q}
    [Finite ((m : Q) × (i ⟶ m))] [Finite ((m : Q) × (j ⟶ m))]
    (a : i ⟶ j) (b : j ⟶ l) :
    (gradedArrowExtClass k a).comp ((gradedArrowExtClass k b).mapExactFunctor
      (GradedModuleCat.shift (integerGrade k Q)).functor) (show 1 + 1 = 2 by rfl) = 0 := by
  let := hasProjectiveDimensionLT_two_gradedVertexSimple k Q i
  exact Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl

end TauCeti.PathAlgebra
