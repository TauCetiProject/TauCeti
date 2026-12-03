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
def namedArrowProjection {i j : Q} (a : i ⟶ j) :
    gradedArrowSum k Q i ⟶ (gradedVertexSimple k Q j).shiftObj 1 :=
  let M := fun b : (l : Q) × (i ⟶ l) => (gradedVertexProjective k Q b.1).shiftObj 1
  let p : gradedArrowSum k Q i ⟶ M ⟨j, a⟩ :=
    GradedModuleCat.ofHom (DirectSum.component (pathAlgebra k Q) _ (fun b => M b) ⟨j, a⟩) <|
      LinearMap.isHomogeneous_def.2 fun _ _ hx => by
        rw [add_zero]
        exact (GradedModuleCat.mem_coproductCofan_pt_piece_iff M).mp hx ⟨j, a⟩
  p ≫ (GradedModuleCat.shiftFunctor 1).map (gradedVertexProjectiveToSimple k Q j)

variable [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))]

/-- The degree-one class extracted from the first-arrow resolution by projecting onto
the shifted summand corresponding to `a` and then taking its head. -/
@[expose]
def gradedArrowExtClass {i j : Q} [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    Ext.{t} (gradedVertexSimple k Q i) ((gradedVertexSimple k Q j).shiftObj 1) 1 :=
  let r := gradedVertexSimpleProjectiveResolution k Q i
  let first := (r.toProjectiveResolutionXIso 1).hom ≫
    eqToHom (gradedVertexSimpleProjectiveResolution_termObj_one k Q i)
  r.toProjectiveResolution.extMk (first ≫ namedArrowProjection k a) 2 rfl (by
    rw [r.toProjectiveResolution_complex_d 1,
      gradedVertexSimpleProjectiveResolution_differential_succ]
    simp)

/-- An arrow determines a nonzero homogeneous Yoneda class over a nontrivial coefficient ring. -/
theorem gradedArrowExtClass_ne_zero [Nontrivial k] {i j : Q}
    [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    gradedArrowExtClass k a ≠ 0 := by
  classical
  intro h
  have hconc (p : ℤ) (hp : p ≠ 0) : (gradedVertexSimple k Q j).grading.piece p = ⊥ := by
    rw [gradedVertexSimple_def]
    exact gradedPositiveMulQuotient_piece_eq_bot (fun _ h => integerGrade_eq_bot_of_neg k Q h)
      (vertexIdempotent_mul_self j) (vertexIdempotent_mem_integerGrade_zero k Q j) hp
  let l := isLinear_gradedVertexSimpleProjectiveResolution k Q i
  let f := eqToHom (gradedVertexSimpleProjectiveResolution_termObj_one k Q i)
  have hf : l.extLinearEquivShiftObj hconc 0 (f ≫ namedArrowProjection k a) =
      gradedArrowExtClass k a :=
    l.extLinearEquivShiftObj_apply hconc 0 (f ≫ namedArrowProjection k a)
  have hcomp := (l.extLinearEquivShiftObj hconc 0).map_eq_zero_iff.mp (hf.trans h)
  have hc : namedArrowProjection k a = 0 := by
    apply (cancel_epi f).1
    simpa only [Limits.comp_zero] using hcomp
  have hs : Function.Surjective (namedArrowProjection k a).hom := by
    intro y
    obtain ⟨x, hx⟩ := (GradedModuleCat.epi_iff_surjective
      (gradedVertexProjectiveToSimple k Q j)).mp inferInstance y
    let M := fun b : (l : Q) × (i ⟶ l) => (gradedVertexProjective k Q b.1).shiftObj 1
    refine ⟨DirectSum.of (fun b => (M b : Type (max u v w))) ⟨j, a⟩ x, ?_⟩
    change (gradedVertexProjectiveToSimple k Q j).hom
      ((DirectSum.of (fun b => (M b : Type (max u v w))) ⟨j, a⟩ x) ⟨j, a⟩) = y
    rwa [DirectSum.of_eq_same]
  have : Nontrivial (gradedVertexSimple k Q j) := by
    rw [gradedVertexSimple_def]
    let he := vertexIdempotent_mem_integerGrade_zero k Q j
    refine ⟨gradedPositiveMulQuotientMk he (spanSingletonGenerator _), 0, ?_⟩
    rw [Ne, gradedPositiveMulQuotientMk_eq_zero_iff, coe_spanSingletonGenerator,
      gradedPositiveMulIdeal_vertexIdempotent_eq_span_range_ofArrow]
    refine fun hm => vertexIdempotent_notMem_arrowIdeal (k := k) j
      ((Ideal.span_le.mpr ?_) hm)
    rintro _ ⟨b, rfl⟩
    exact ofArrow_mem_arrowIdeal b.2
  obtain ⟨y, hy⟩ := exists_ne (0 : gradedVertexSimple k Q j)
  obtain ⟨x, hx⟩ := hs y
  exact hy (by simpa [hc] using hx.symm)

/-- In the full path algebra the Yoneda product for `i ⟶ j ⟶ l` is zero. In composition order
the factor for `a` is applied first and the factor for `b` is shifted to start at `Sⱼ{1}`. -/
theorem gradedArrowExtClass_comp_shift {i j l : Q}
    [Finite ((m : Q) × (i ⟶ m))] [Finite ((m : Q) × (j ⟶ m))]
    (a : i ⟶ j) (b : j ⟶ l) :
    (gradedArrowExtClass k a).comp ((gradedArrowExtClass k b).mapExactFunctor
      (GradedModuleCat.shift (integerGrade k Q)).functor) (show 1 + 1 = 2 by rfl) = 0 := by
  let := hasProjectiveDimensionLT_two_gradedVertexSimple k Q i
  exact Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 le_rfl

end TauCeti.PathAlgebra
