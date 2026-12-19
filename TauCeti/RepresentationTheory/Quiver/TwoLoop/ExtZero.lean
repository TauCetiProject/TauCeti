/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.TwoLoop.GradedExt
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.ExtZero

/-!
# Degree-zero Ext for the two-loop quotient

For the cyclic module `X = kQ / (x yⁿ : n ≥ 0)` and the vertex simple `S`, forgetting the
path-length grading identifies the sum of the internally graded degree-zero Ext spaces with
ungraded degree-zero Ext. Both are one-dimensional: only internal degree zero contributes.
Together with the failure in degree one, this shows why checking Hom alone cannot establish an
Ext comparison.

The computation uses the cokernel presentation of `X`: every map from the regular module to a
shift of `S` kills the defining ideal, because all its generators act by zero on `S`. The
comparison itself is `TauCeti.GradedModuleCat.gradedExtZeroForgetEquiv`, applied using finite
generation of `X`; no Noetherian hypothesis is needed in degree zero.
-/

public section

noncomputable section

namespace TauCeti.Quiver.TwoLoop

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits PathAlgebra
open scoped _root_.DirectSum Pointwise

universe w w' t

variable (k : Type t)

attribute [local instance] integerGradedAlgebra

section CommRing

variable [CommRing k]

/-- The two-loop quotient is finitely generated, as a quotient of the regular module. -/
instance finite_gradedXyWordQuotient : Module.Finite (pathAlgebra k TwoLoop)
    (gradedXyWordQuotient k) := by
  have : Module.Finite (pathAlgebra k TwoLoop) (gradedRegular k) :=
    Module.Finite.span_of_finite _ (Set.finite_singleton 1)
  exact Module.Finite.of_surjective (gradedXyWordQuotientπ k).hom
    ((GradedModuleCat.epi_iff_surjective _).1 (shortExact_xyWordPresentation k).epi_g)

private theorem inclusion_comp_eq_zero (j : ℤ)
    (g : gradedRegular k ⟶ (gradedVertexSimple k TwoLoop vertex).shiftObj j) :
    gradedXyWordIdealInclusion k ≫ g = 0 := by
  apply GradedModuleCat.hom_ext
  apply (xyWordIdealBasis k).ext
  intro n
  rw [GradedModuleCat.hom_comp, LinearMap.comp_apply,
    gradedXyWordIdealInclusion_hom_xyWordIdealBasis, map_smul]
  exact xyWord_smul_gradedVertexSimple n _

private theorem precomp_quotient_bijective (j : ℤ) :
    Function.Bijective (Linear.leftComp k
      ((gradedVertexSimple k TwoLoop vertex).shiftObj j) (gradedXyWordQuotientπ k)) := by
  let : Epi (gradedXyWordQuotientπ k) := (shortExact_xyWordPresentation k).epi_g
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · exact (cancel_epi (gradedXyWordQuotientπ k)).1 h
  · exact ⟨(isColimitGradedXyWordQuotient k).desc
      (CokernelCofork.ofπ f (inclusion_comp_eq_zero k j f)),
      (isColimitGradedXyWordQuotient k).fac _ WalkingParallelPair.one⟩

private def homRegularEquiv (j : ℤ) :
    (gradedXyWordQuotient k ⟶ (gradedVertexSimple k TwoLoop vertex).shiftObj j) ≃ₗ[k]
      ↥(((gradedVertexSimple k TwoLoop vertex).shiftObj j).grading.piece 0) :=
  (LinearEquiv.ofBijective _ (precomp_quotient_bijective k j)).trans
    ((GradedModuleCat.ofIdealSpanSingletonHomEquiv (IsIdempotentElem.one)
      (SetLike.one_mem_graded _) _ _).trans
      (LinearEquiv.ofEq _ _ (one_smul _ _)))

/-- A map from the cyclic quotient to `S{j}` vanishes unless `j = 0`. -/
theorem subsingleton_hom_gradedXyWordQuotient_shiftObj (j : ℤ) (hj : j ≠ 0) :
    Subsingleton (gradedXyWordQuotient k ⟶
      (gradedVertexSimple k TwoLoop vertex).shiftObj j) := by
  have hpiece : ((gradedVertexSimple k TwoLoop vertex).shiftObj j).grading.piece 0 = ⊥ :=
    GradedModuleCat.shiftObj_piece_eq_bot_of_concentrated
      (fun q hq => gradedVertexSimple_piece_eq_bot k TwoLoop vertex hq) j 0 (by omega)
  have : Subsingleton ↥(((gradedVertexSimple k TwoLoop vertex).shiftObj j).grading.piece 0) := by
    rw [hpiece]
    infer_instance
  exact (homRegularEquiv k j).injective.subsingleton

end CommRing

variable [Field k]

private theorem finrank_hom_gradedXyWordQuotient_shiftObj_zero :
    Module.finrank k (gradedXyWordQuotient k ⟶
      (gradedVertexSimple k TwoLoop vertex).shiftObj 0) = 1 := by
  have hpiece : ((gradedVertexSimple k TwoLoop vertex).shiftObj 0).grading.piece 0 = ⊤ := by
    ext x
    rw [GradedModuleCat.mem_shiftObj_piece_iff]
    simp only [sub_zero]
    rw [GradedModuleCat.piece_eq_top_of_concentrated
      (fun q hq => gradedVertexSimple_piece_eq_bot k TwoLoop vertex hq)]
  have e := (homRegularEquiv k 0).trans
    ((LinearEquiv.ofEq _ _ hpiece).trans (Submodule.topEquiv : _ ≃ₗ[k]
      gradedVertexSimple k TwoLoop vertex))
  exact e.finrank_eq.trans (finrank_gradedVertexSimple k TwoLoop vertex)

/-- The graded Hom space from the cyclic quotient to the vertex simple is one-dimensional. -/
@[simp]
theorem finrank_hom_gradedXyWordQuotient :
    Module.finrank k (gradedXyWordQuotient k ⟶ gradedVertexSimple k TwoLoop vertex) = 1 := by
  have ez := Linear.homCongr k (Iso.refl (gradedXyWordQuotient k))
    ((GradedModuleCat.shiftFunctorZeroIso (integerGrade k TwoLoop)).app
      (gradedVertexSimple k TwoLoop vertex))
  exact ez.finrank_eq.symm.trans (finrank_hom_gradedXyWordQuotient_shiftObj_zero k)

variable [HasExt.{w} (GradedModuleCat.{t} (integerGrade k TwoLoop))]

private def gradedExtZeroHomEquiv (j : ℤ) :
    GradedExt.{w} (GradedModuleCat.shift (integerGrade k TwoLoop))
      (gradedXyWordQuotient k) (gradedVertexSimple k TwoLoop vertex) 0 j ≃ₗ[k]
        (gradedXyWordQuotient k ⟶ (gradedVertexSimple k TwoLoop vertex).shiftObj j) :=
  (Ext.linearEquiv₀ (R := k)).trans
    (GradedModuleCat.homShiftPowEquiv (integerGrade k TwoLoop) _ _ j)

/-- The internally graded degree-zero Ext space is `k` in internal degree zero and vanishes
in every other internal degree. -/
@[simp]
theorem finrank_gradedExt_zero (j : ℤ) :
    Module.finrank k (GradedExt.{w} (GradedModuleCat.shift (integerGrade k TwoLoop))
      (gradedXyWordQuotient k) (gradedVertexSimple k TwoLoop vertex) 0 j) =
        if j = 0 then 1 else 0 := by
  rw [(gradedExtZeroHomEquiv k j).finrank_eq]
  split_ifs with hj
  · subst j
    exact finrank_hom_gradedXyWordQuotient_shiftObj_zero k
  · have := subsingleton_hom_gradedXyWordQuotient_shiftObj k j hj
    exact Module.finrank_zero_of_subsingleton

/-- In degree zero the sum of the internally graded Ext spaces is one-dimensional. -/
@[simp]
theorem finrank_directSum_gradedExt_zero :
    Module.finrank k (⨁ j : ℤ, GradedExt.{w}
      (GradedModuleCat.shift (integerGrade k TwoLoop))
      (gradedXyWordQuotient k) (gradedVertexSimple k TwoLoop vertex) 0 j) = 1 := by
  have hsub (j : ℤ) (hj : j ≠ 0) : Subsingleton (GradedExt.{w}
      (GradedModuleCat.shift (integerGrade k TwoLoop))
      (gradedXyWordQuotient k) (gradedVertexSimple k TwoLoop vertex) 0 j) := by
    have := subsingleton_hom_gradedXyWordQuotient_shiftObj k j hj
    exact (gradedExtZeroHomEquiv k j).injective.subsingleton
  rw [(DirectSum.componentLinearEquiv _ 0 hsub).finrank_eq, finrank_gradedExt_zero]
  simp

variable [HasExt.{w'} (ModuleCat.{t} (pathAlgebra k TwoLoop))]

omit [HasExt.{w} (GradedModuleCat.{t} (integerGrade k TwoLoop))] in
/-- The ungraded degree-zero Ext space is also one-dimensional. The equivalence used here is
the canonical comparison obtained by forgetting the grading, which is valid for this cyclic
source even though the path algebra is not Noetherian. -/
@[simp]
theorem finrank_ext_zero :
    Module.finrank k (Ext.{w'}
      (GradedModuleCat.toModuleCat.obj (gradedXyWordQuotient k))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k TwoLoop vertex)) 0) = 1 := by
  have := HasExt.standard (GradedModuleCat.{t} (integerGrade k TwoLoop))
  exact (GradedModuleCat.gradedExtZeroForgetEquiv.{t + 1, w'} (integerGrade k TwoLoop)
    (gradedXyWordQuotient k) (gradedVertexSimple k TwoLoop vertex)).finrank_eq.symm.trans
      (finrank_directSum_gradedExt_zero.{t + 1} k)

end TauCeti.Quiver.TwoLoop
