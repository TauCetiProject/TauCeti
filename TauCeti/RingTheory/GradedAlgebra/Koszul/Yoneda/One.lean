/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.FirstLetter
public import TauCeti.Algebra.Homology.Ext.ProjectivePresentation.Basic

/-!
# Degree-one right Yoneda classes

Pushing the augmentation extension forward identifies maps from its kernel to a target
concentrated in degree one with graded Ext in degree one. For any nonnegative grading, these
maps are equivalently maps out of the induced degree-one module, since only the bottom
component of the positive ideal contributes.

This module is adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian GradedModuleCat
open scoped DegreeZeroRight

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
  firstLetterRightModule firstLetterRightTower

local notation "H" => G.rightAugmentationModule
local notation "K₁" => G.rightPositiveIdealModule

/-- The regular augmentation sequence in the category of graded right modules. -/
abbrev rightHeadSequence := ShortComplex.mk
  (kernelι (gradedPositiveMulQuotientπ (SetLike.one_mem_graded G.opposite.piece)))
  (gradedPositiveMulQuotientπ (SetLike.one_mem_graded G.opposite.piece)) (kernelι_comp _)

/-- The regular augmentation sequence is short exact. -/
theorem rightHeadSequence_shortExact : G.rightHeadSequence.ShortExact :=
  shortExact_kernelι _ (by
    simpa only [gradedPositiveMulQuotientπ_hom] using
      gradedPositiveMulQuotientMk_surjective (SetLike.one_mem_graded G.opposite.piece))

/-- Push forward the extension of the right augmentation module by its positive right ideal. -/
abbrev rightAugmentationBoundary [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (Y : GradedModuleCat.{u} G.opposite.piece) :
    (K₁ ⟶ Y) →ₗ[k] Ext.{w} H Y 1 :=
  homBoundary k G.rightHeadSequence_shortExact Y

private theorem rightHead_hom_subsingleton (Y : GradedModuleCat.{u} G.opposite.piece)
    (hY : Y.grading.piece 0 = ⊥) : Subsingleton (G.rightHeadSequence.X₂ ⟶ Y) :=
  subsingleton_hom_of_isGeneratedInDegree
    (isGeneratedInDegree_ofIdeal_span_singleton (SetLike.one_mem_graded G.opposite.piece)) hY

/-- Every class in degree one is uniquely the pushout of the augmentation extension when
the target's internal degree-zero piece vanishes. -/
def rightAugmentationBoundaryEquiv [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (Y : GradedModuleCat.{u} G.opposite.piece)
    (hY : Y.grading.piece 0 = ⊥) :
    (K₁ ⟶ Y) ≃ₗ[k] Ext.{w} H Y 1 := by
  haveI := G.rightHead_hom_subsingleton Y hY
  exact ProjectivePresentationChain.boundaryEquiv k (S := G.rightHeadSequence) (.nil H)
    G.rightHeadSequence_shortExact Y

/-- The comparison evaluates on a morphism by chronological Yoneda composition. -/
@[simp] theorem rightAugmentationBoundaryEquiv_apply
    [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)] (Y : GradedModuleCat.{u} G.opposite.piece)
    (hY : Y.grading.piece 0 = ⊥) (f : K₁ ⟶ Y) :
    G.rightAugmentationBoundaryEquiv Y hY f =
      G.rightHeadSequence_shortExact.extClass.comp
        (Ext.mk₀ f) (add_zero 1) := by
  have := G.rightHead_hom_subsingleton Y hY
  refine (ProjectivePresentationChain.boundaryEquiv_apply k (S := G.rightHeadSequence)
    (.nil H) G.rightHeadSequence_shortExact Y f).trans ?_
  simp only [ProjectivePresentationChain.boundary_def, ProjectivePresentationChain.extension_snoc,
    ProjectivePresentationChain.extension_nil, Ext.mk₀_id_comp]

/-- The first graded self-Ext of the right augmentation module is computed by maps from
the actual induced module, with the target shifted to internal degree one. -/
def firstLetterHomEquivExt [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (hn : ∀ p < 0, G.piece p = ⊥) :
    (G.firstLetterModule ⟶ G.rightAugmentationModule.shiftObj 1) ≃ₗ[k]
      Ext.{w} H (G.rightAugmentationModule.shiftObj 1) 1 := by
  let hc := G.rightAugmentationModule_shiftObj_piece_eq_bot hn 1
  exact (G.firstPresentationHomEquiv hn _ hc).symm.trans
    (G.rightAugmentationBoundaryEquiv _ (hc 0 (by decide)))

/-- The class of a letter map is the augmentation boundary of its descended representative. -/
theorem firstLetterHomEquivExt_apply
    [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (hn : ∀ p < 0, G.piece p = ⊥) (g : G.firstLetterModule ⟶ (H).shiftObj 1) :
    G.firstLetterHomEquivExt hn g =
      G.rightAugmentationBoundary _ ((G.firstPresentationHomEquiv hn _
        (G.rightAugmentationModule_shiftObj_piece_eq_bot hn 1)).symm g) := by
  rw [firstLetterHomEquivExt, LinearEquiv.trans_apply, G.rightAugmentationBoundaryEquiv_apply,
    rightAugmentationBoundary, homBoundary_apply]

/-- The letter map of an Ext class restricts its augmentation representative along the
first presentation. -/
theorem firstLetterHomEquivExt_symm_apply
    [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (hn : ∀ p < 0, G.piece p = ⊥) (e : Ext.{w} H ((H).shiftObj 1) 1) :
    (G.firstLetterHomEquivExt hn).symm e =
      G.firstPresentationMap ≫ (G.rightAugmentationBoundaryEquiv _
        (G.rightAugmentationModule_shiftObj_piece_eq_bot hn 1 0 (by decide))).symm e := by
  rw [firstLetterHomEquivExt, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    G.firstPresentationHomEquiv_apply]

/-- The Ext class of a descended letter map is the pushout of the regular augmentation. -/
theorem firstLetterHomEquivExt_comp
    [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (hn : ∀ p < 0, G.piece p = ⊥) (f : K₁ ⟶ (H).shiftObj 1) :
    G.firstLetterHomEquivExt hn (G.firstPresentationMap ≫ f) =
      G.rightAugmentationBoundary _ f := by
  rw [G.firstLetterHomEquivExt_apply, ← G.firstPresentationHomEquiv_apply hn _
    (G.rightAugmentationModule_shiftObj_piece_eq_bot hn 1) f, LinearEquiv.symm_apply_apply]

end TauCeti.InternalGrading
