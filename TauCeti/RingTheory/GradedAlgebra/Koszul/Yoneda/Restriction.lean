/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.DoubleOrthogonal
public import TauCeti.RingTheory.GradedAlgebra.Koszul.HomogeneousRelations
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Quadratic
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.RightDual
import TauCeti.Algebra.Module.GradedModule.Bottom

/-!
# Restriction to quadratic relations

For a nonnegative grading the kernel of the first presentation starts in degree two.
Consequently projection to its quadratic strand intertwines the right action with the
degree-zero component of the scalar. This extends every right-linear functional on the
relations to a graded map to the twice shifted augmentation module, even when the
presentation fails to surject onto the positive ideal.

This module is adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open GradedModuleCat CategoryTheory MulOpposite _root_.DirectSum
open scoped FirstLetter

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm firstLetterRightModule
  firstLetterRightTower
attribute [local instance 100] BalancedTensorProduct.rightModule

local notation "S₀" => G.piece 0
local notation "L" => G.firstSyzygySequence.X₁
local notation "R" => RelativeQuadraticAlgebra.rightRelations G.degreeTwoRelations
local notation "R₂" => LinearMap.ker (G.firstLetterMul 1)
local notation "F" => CategoryTheory.Equivalence.functor (GradedModuleCat.shift G.opposite.piece)
local notation "Y₂" => GradedModuleCat.shiftObj (G.rightAugmentationModule.shiftObj 1) 1
local notation "Y" => CategoryTheory.Functor.obj F (G.rightAugmentationModule.shiftObj 1)
local notation "π₂" => homogeneousComponent G.firstSyzygySequence.X₁.grading.piece 2

private theorem mem_relation_iff (z : G.firstLetterStrand 1) :
    z ∈ R ↔ G.firstLetterMul 1 z = 0 :=
  (RelativeQuadraticAlgebra.mem_rightRelations_iff _ z).trans (G.mem_degreeTwoRelations_iff z)

/-- Restrict the action on the kernel from the opposite algebra to its degree-zero subring. -/
local instance syzygyRight : Module S₀ᵐᵒᵖ L := FirstLetter.rightBaseModule G L

private def relationInclusion : R →ₗ[S₀ᵐᵒᵖ] L where
  toFun r := G.quadraticSyzygy ⟨r.val, (mem_relation_iff G r.val).1 r.prop⟩
  map_add' r s := by
    apply Subtype.ext
    -- The kernel inherits addition from the induced module.
    change (G.quadraticSyzygy _).val = (G.quadraticSyzygy _).val + (G.quadraticSyzygy _).val
    simp only [G.quadraticSyzygy_val]
    exact (G.firstLetterInclusion 1).map_add r.val s.val
  map_smul' b r := by
    apply Subtype.ext
    -- The restricted action on the kernel multiplies by the same scalar in the algebra.
    change (G.quadraticSyzygy _).val = op b.unop.val • (G.quadraticSyzygy _).val
    rw [G.quadraticSyzygy_val, G.quadraticSyzygy_val]
    exact G.firstLetterInclusion_op_smul b r.val

private theorem relationInclusion_injective : Function.Injective (relationInclusion G) := by
  intro r s h
  have he := congrArg (fun x : L => x.val) h
  simp only [relationInclusion, LinearMap.coe_mk, AddHom.coe_mk, G.quadraticSyzygy_val] at he
  apply Subtype.ext
  rw [← G.firstLetterProjection_inclusion 1 r.val, he, G.firstLetterProjection_inclusion]

private def relationPart (x : L) : R :=
  ⟨G.firstLetterProjection 1 (π₂ x).val, by
    obtain ⟨z, hz, he⟩ := (G.mem_kernelObj_firstPresentationMap_piece_iff 1 (π₂ x)).1
      (homogeneousComponent_mem _ _ _)
    rw [← he, G.firstLetterProjection_inclusion]
    exact (mem_relation_iff G z).2 hz⟩

private theorem relationInclusion_relationPart (x : L) :
    relationInclusion G (relationPart G x) = π₂ x := by
  obtain ⟨z, -, he⟩ := (G.mem_kernelObj_firstPresentationMap_piece_iff 1 (π₂ x)).1
    (homogeneousComponent_mem _ _ _)
  apply Subtype.ext
  simp only [relationInclusion, LinearMap.coe_mk, AddHom.coe_mk, G.quadraticSyzygy_val,
    relationPart]
  rw [← he, G.firstLetterProjection_inclusion]

variable (hn : ∀ p < 0, G.piece p = ⊥)

include hn in
/-- Over a nonnegatively graded algebra, the presentation kernel vanishes below degree two. -/
theorem firstSyzygySequence_X₁_piece_eq_bot_of_lt {p : ℤ} (hp : p < 2) :
    (L).grading.piece p = ⊥ := by
  by_cases h : p = 1
  · subst p
    refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_
    exact G.firstPresentationMap_injOn
      ((mem_ker_piece G.firstLetterModule.grading G.firstPresentationMap.isHomogeneous).1 hx)
      (Submodule.zero_mem _) (x.prop.trans (map_zero _).symm)
  · let _ := G.firstLetterModule.gradedSMul
    exact G.firstLetterModule.grading.ker_piece_eq_bot G.firstPresentationMap.isHomogeneous
      (G.isGeneratedInDegree_one_firstLetterModule.piece_eq_bot_of_lt G.opposite.piece
        (G.opposite_piece_eq_bot_of_neg hn) (by omega : p < 1))

include hn in
private theorem relationPart_smul (a : Aᵐᵒᵖ) (x : L) :
    relationPart G (a • x) = op (decompose G.piece a.unop 0) • relationPart G x := by
  let _ := (L).gradedSMul
  have h := homogeneousComponent_smul_of_bottom G.opposite.piece (L).grading
    (G.opposite_piece_eq_bot_of_neg hn) (fun _ => G.firstSyzygySequence_X₁_piece_eq_bot_of_lt hn)
  apply relationInclusion_injective G
  rw [map_smul, relationInclusion_relationPart, relationInclusion_relationPart,
    h, FirstLetter.rightBaseModule_smul, unop_op]
  congr 1
  exact unop_injective (G.unop_decompose_opposite 0 a)

private def extendRelation (f : R →ₗ[S₀ᵐᵒᵖ] S₀) : L ⟶ Y₂ := by
  let : GradedAlgebra G.opposite.piece := G.opposite.gradedAlgebra
  have hY : ∀ p, p ≠ 2 → (Y₂).grading.piece p = ⊥ :=
    G.rightAugmentationModule_shiftObj_shiftObj_piece_eq_bot hn 1 1
  let l : L →ₗ[Aᵐᵒᵖ] Y₂ :=
    { toFun x := G.rightHeadCoordinate hn (f (relationPart G x))
      map_add' x y := by
        have he : relationPart G (x + y) = relationPart G x + relationPart G y := by
          apply relationInclusion_injective G
          rw [map_add, relationInclusion_relationPart, relationInclusion_relationPart,
            relationInclusion_relationPart, map_add]
        rw [he, map_add, map_add]
      map_smul' a x := by
        rw [relationPart_smul G hn, f.map_smul, MulOpposite.smul_eq_mul_unop,
          G.rightHeadCoordinate_mul hn, unop_op, RingHom.id_apply,
          smul_eq_decompose_zero_smul_of_concentrated hY a]
        congr 1
        exact unop_injective (G.unop_decompose_opposite 0 a).symm }
  refine ofHom l (LinearMap.isHomogeneous_def.2 fun p x hx => ?_)
  rw [add_zero]
  by_cases hp : p = 2
  · subst p
    rw [piece_eq_top_of_concentrated hY]
    exact Submodule.mem_top
  · have he : relationPart G x = 0 := by
      apply relationInclusion_injective G
      rw [relationInclusion_relationPart, homogeneousComponent_apply_of_mem_ne _ hx hp, map_zero]
    simp only [l, LinearMap.coe_mk, AddHom.coe_mk, he, map_zero]
    exact Submodule.zero_mem _

private theorem extendRelation_apply (f : R →ₗ[S₀ᵐᵒᵖ] S₀) (x : L) :
    (extendRelation G hn f).hom x = G.rightHeadCoordinate hn (f (relationPart G x)) := by
  simp only [extendRelation, hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]

private theorem relationPart_quadraticSyzygy (r : R₂) :
    relationPart G (G.quadraticSyzygy r) = ⟨r.val, (mem_relation_iff G r.val).2 r.prop⟩ := by
  apply relationInclusion_injective G
  rw [relationInclusion_relationPart,
    homogeneousComponent_apply_of_mem _ (G.quadraticSyzygy_mem r)]
  rfl

private def restrictRelation (g : L ⟶ Y₂) : R →ₗ[S₀ᵐᵒᵖ] S₀ where
  toFun r := (G.rightHeadCoordinate hn).symm (g.hom (relationInclusion G r))
  map_add' r s := by
    rw [map_add, map_add]
    exact (G.rightHeadCoordinate hn).symm.map_add _ _
  map_smul' b r := by
    apply (G.rightHeadCoordinate hn).injective
    rw [LinearEquiv.apply_symm_apply, (relationInclusion G).map_smul,
      FirstLetter.rightBaseModule_smul,
      g.hom.map_smul, RingHom.id_apply, MulOpposite.smul_eq_mul_unop, G.rightHeadCoordinate_mul,
      LinearEquiv.apply_symm_apply]

/-- Right-linear functionals on the quadratic relations correspond to graded maps from the
second syzygy to the augmentation module shifted twice. -/
def relationDualEquivHom : (R →ₗ[S₀ᵐᵒᵖ] S₀) ≃ₗ[k] (L ⟶ Y) :=
  -- The shift functor acts on objects by shifting the module grading.
  show (R →ₗ[S₀ᵐᵒᵖ] S₀) ≃ₗ[k] (L ⟶ Y₂) from
    { toFun := extendRelation G hn
      invFun := restrictRelation G hn
      left_inv f := by
        apply LinearMap.ext
        intro r
        let z : R₂ := ⟨r.val, (mem_relation_iff G r.val).1 r.prop⟩
        -- Restriction takes the head coordinate at the cycle represented by z.
        change (G.rightHeadCoordinate hn).symm
          ((extendRelation G hn f).hom (G.quadraticSyzygy z)) = _
        rw [extendRelation_apply, relationPart_quadraticSyzygy, LinearEquiv.symm_apply_apply]
      right_inv g := by
        apply G.quadraticSyzygy_hom_ext
          (G.rightAugmentationModule_shiftObj_shiftObj_piece_eq_bot hn 1 1)
        intro r
        rw [extendRelation_apply, relationPart_quadraticSyzygy]
        exact (G.rightHeadCoordinate hn).apply_symm_apply _
      map_add' f g := by
        apply GradedModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rw [GradedModuleCat.hom_add, LinearMap.add_apply, extendRelation_apply,
          extendRelation_apply,
          extendRelation_apply, LinearMap.add_apply, map_add]
      map_smul' c f := by
        apply GradedModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rw [RingHom.id_apply, GradedModuleCat.hom_smul, LinearMap.smul_apply,
          extendRelation_apply, extendRelation_apply, LinearMap.smul_apply, map_smul] }

/-- Extension of a functional evaluates in head coordinates on a quadratic syzygy. -/
@[simp↓] theorem relationDualEquivHom_apply (f : R →ₗ[S₀ᵐᵒᵖ] S₀) (r : R₂) :
    (G.relationDualEquivHom hn f).hom (G.quadraticSyzygy r) =
      G.rightHeadCoordinate hn (f ⟨r.val, (RelativeQuadraticAlgebra.mem_rightRelations_iff _ _).2
        ((G.mem_degreeTwoRelations_iff r.val).2 r.prop)⟩) := by
  -- The forward map of the equivalence is the graded extension by zero.
  change (extendRelation G hn f).hom (G.quadraticSyzygy r) = _
  rw [extendRelation_apply, relationPart_quadraticSyzygy]

/-- Restriction reads the head coordinate at the corresponding quadratic syzygy. -/
@[simp↓] theorem relationDualEquivHom_symm_apply (g : L ⟶ Y) (r : R) :
    (G.relationDualEquivHom hn).symm g r = (G.rightHeadCoordinate hn).symm
      (g.hom (G.quadraticSyzygy ⟨r.val, (G.mem_degreeTwoRelations_iff r.val).1
        ((RelativeQuadraticAlgebra.mem_rightRelations_iff _ _).1 r.prop)⟩)) := by
  unfold relationDualEquivHom restrictRelation relationInclusion
  rfl

end TauCeti.InternalGrading
