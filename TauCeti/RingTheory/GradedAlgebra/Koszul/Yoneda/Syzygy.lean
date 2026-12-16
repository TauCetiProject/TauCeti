/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.ProjectivePresentation.Basic
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.One

/-!
# Positive Yoneda products on the first two right syzygies

Pulling a positive extension back along a representative on the augmentation ideal
computes its product with the degree-one boundary. For a second degree-one class, a morphism
of presentations computes this product as the second boundary of the induced map on the
second syzygy.

This module is adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.InternalGrading

open scoped DegreeZeroRight

open GradedModuleCat

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
  firstLetterRightModule firstLetterRightTower

local notation "C" => GradedModuleCat G.opposite.piece
local notation "H" => G.rightAugmentationModule
local notation "I₁" => G.rightPositiveIdealModule

/-- The short complex presenting the positive right ideal by induced letters. -/
abbrev firstSyzygySequence := ShortComplex.mk (kernelι G.firstPresentationMap)
  G.firstPresentationMap (kernelι_comp _)

/-- Surjectivity of multiplication by the letters makes its kernel sequence short exact. -/
theorem firstSyzygySequence_shortExact [Epi G.firstPresentationMap] :
    G.firstSyzygySequence.ShortExact :=
  shortExact_kernelι _ ((GradedModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The regular presentation as a one-step projective chain. -/
abbrev rightHeadChain : ProjectivePresentationChain C 1 H I₁ :=
  (.snoc (.nil H) G.rightHeadSequence_shortExact inferInstance)

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]

theorem rightHeadChain_extension :
    G.rightHeadChain.extension = G.rightHeadSequence_shortExact.extClass := by
  simp [rightHeadChain]

theorem rightHeadChain_boundary {Y : C} (f : I₁ ⟶ Y) :
    G.rightHeadChain.boundary f = G.rightAugmentationBoundary Y f := by
  rw [ProjectivePresentationChain.boundary_def, rightHeadChain_extension,
    rightAugmentationBoundary, homBoundary_apply]

/-- Dimension shifting on the first right syzygy in every positive degree. -/
def rightSyzygyExtEquiv (Y : C) (n : ℕ) :
    Ext.{w} I₁ Y (n + 1) ≃ₗ[k] Ext.{w} H Y (n + 2) := by
  let hS := G.rightHeadSequence_shortExact
  exact LinearEquiv.ofBijective (Ext.precompOfLinear hS.extClass k Y (by omega))
    (precomp_extClass_bijective hS Y n)

/-- Applying dimension shift is composition with the augmentation extension. -/
theorem rightSyzygyExtEquiv_apply (Y : C) (n : ℕ) (x : Ext.{w} I₁ Y (n + 1)) :
    G.rightSyzygyExtEquiv Y n x =
      G.rightHeadSequence_shortExact.extClass.comp x
        (by omega) := by
  unfold rightSyzygyExtEquiv
  exact LinearEquiv.ofBijective_apply _ _

/-- A degree-one class followed by any positive class is computed by pulling the latter
back to the augmentation ideal before applying the dimension shift. -/
theorem rightAugmentationBoundary_comp {X Y : C} (f : I₁ ⟶ X) (n : ℕ)
    (b : Ext.{w} X Y (n + 1)) :
    (G.rightAugmentationBoundary X f).comp b (show 1 + (n + 1) = n + 2 by omega) =
      G.rightSyzygyExtEquiv Y n ((Ext.mk₀ f).comp b (zero_add _)) := by
  rw [rightAugmentationBoundary, homBoundary_apply, rightSyzygyExtEquiv_apply]
  exact Ext.comp_assoc _ _ _ (add_zero 1) (zero_add _) (by omega)

/-- A map from the second right syzygy determines an actual two-extension. -/
def secondBoundary [Epi G.firstPresentationMap]
    (Y : C) : (G.firstSyzygySequence.X₁ ⟶ Y) →ₗ[k] Ext.{w} H Y 2 :=
  G.rightHeadChain.boundaryOfShortExact k G.firstSyzygySequence_shortExact Y

/-- The second boundary first pushes out the presentation and then shifts along the
augmentation sequence. -/
theorem secondBoundary_apply [Epi G.firstPresentationMap]
    (Y : C) (f : G.firstSyzygySequence.X₁ ⟶ Y) :
    G.secondBoundary Y f =
      G.rightSyzygyExtEquiv Y 0 (homBoundary k G.firstSyzygySequence_shortExact Y f) := by
  rw [secondBoundary, ProjectivePresentationChain.boundaryOfShortExact_apply,
    rightHeadChain_extension, rightSyzygyExtEquiv_apply]

/-- For a target with zero degree-one component, second-syzygy representatives of a
two-extension are unique. -/
theorem secondBoundary_injective [Epi G.firstPresentationMap]
    (Y : C) (hY : Y.grading.piece 1 = ⊥) :
    Function.Injective (G.secondBoundary Y) := by
  have : Subsingleton (G.firstSyzygySequence.X₂ ⟶ Y) :=
    subsingleton_of_forall_eq 0 (hom_eq_zero_of_isGeneratedInDegree
      (RightInduced.isGeneratedInDegree_term G (G.piece 1) 1) hY)
  exact G.rightHeadChain.boundaryOfShortExact_injective k G.firstSyzygySequence_shortExact Y

/-- A lift to a second presentation computes the Yoneda product on syzygies. The class
represented by the map on the quotients is applied first. -/
theorem rightAugmentationBoundary_comp_homBoundary [Epi G.firstPresentationMap]
    {T : ShortComplex C} (hT : T.ShortExact) (L : G.firstSyzygySequence ⟶ T)
    {Y : C} (g : T.X₁ ⟶ Y) :
    (G.rightAugmentationBoundary T.X₃ L.τ₃).comp (homBoundary k hT Y g) rfl =
      G.secondBoundary Y (L.τ₁ ≫ g) := by
  -- Neither middle term of this last square is assumed projective.
  rw [← G.rightHeadChain_boundary, secondBoundary,
    ProjectivePresentationChain.boundaryOfShortExact_apply, homBoundary_apply, homBoundary_apply]
  exact G.rightHeadChain.boundary_comp_of_naturality
    (G.firstSyzygySequence_shortExact.extClass_naturality hT L) g

end TauCeti.InternalGrading
