/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.One
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Augmentation
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# Right-linear functionals as degree-one Yoneda classes

Evaluation at letters with unit suffix identifies maps from the induced degree-one module
to the shifted regular head with right-linear functionals on the letters. The augmentation
boundary sends these functionals to actual first extensions.

The coordinates on the augmentation module and its first syzygy are developed in
`TauCeti.RingTheory.GradedAlgebra.Koszul.Augmentation`.

Adapted from earlier unpublished formalizations by The Tau Ceti contributors.

## References

Beilinson, Ginzburg, and Soergel, *Koszul duality patterns in representation theory*,
Section 2, especially Definition 2.8.1 and Theorem 2.10.1, describe quadratic duals and
their relation to self-extensions: <https://pages.uoregon.edu/njp/bgs.pdf>.
Here the first-degree right-module comparison is proved under the stated nonnegativity
hypothesis, without the finiteness and semisimplicity hypotheses of the all-degree result.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite GradedModuleCat CategoryTheory CategoryTheory.Abelian _root_.DirectSum
open scoped DegreeZeroRight

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm firstLetterRightModule
  firstLetterRightTower

local notation "S₀" => G.piece 0
local notation "V₁" => G.piece 1
local notation "Y₁" => G.rightAugmentationModule.shiftObj 1
local notation "D₁" => BimoduleRightDual S₀ V₁

variable (hn : ∀ p < 0, G.piece p = ⊥)

private def letterValues (φ : D₁) : V₁ →ₗ[S₀ᵐᵒᵖ] Y₁ :=
  (G.rightHeadCoordinateRight hn).toLinearMap.comp φ

private theorem letterValues_apply (φ : D₁) (v : V₁) :
    letterValues G hn φ v = G.rightHeadCoordinateRight hn (φ v) := by
  rw [letterValues, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

private theorem letterValues_mem (φ : D₁) (v : V₁) :
    letterValues G hn φ v ∈ (Y₁).grading.piece 1 := by
  rw [piece_eq_top_of_concentrated (G.rightAugmentationModule_shiftObj_piece_eq_bot hn 1)]
  trivial

/-- Evaluation at unit suffix identifies graded maps to the shifted head with the right dual. -/
def firstLetterHomEquivRightDual : (G.firstLetterModule ⟶ Y₁) ≃ₗ[k] D₁ where
  toFun g := (G.rightHeadCoordinateRight hn).symm.toLinearMap.comp
    (RightInduced.evalAtUnit G V₁ 1 (N := Y₁) g)
  invFun φ := RightInduced.extendHom G V₁ 1 (letterValues G hn φ) (letterValues_mem G hn φ)
  left_inv g := by
    apply RightInduced.evalAtUnit_injective G V₁ 1
    rw [RightInduced.evalAtUnit_extendHom G V₁ 1]
    apply LinearMap.ext
    intro v
    -- The degree-one shift preserves the carrier of the head.
    erw [letterValues_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact (G.rightHeadCoordinateRight hn).apply_symm_apply _
  right_inv φ := by
    apply LinearMap.ext
    intro v
    dsimp only
    rw [RightInduced.evalAtUnit_extendHom G V₁ 1]
    -- The functional takes values in the same head after shifting.
    erw [LinearMap.comp_apply, letterValues_apply, LinearEquiv.coe_toLinearMap]
    exact (G.rightHeadCoordinateRight hn).symm_apply_apply _
  map_add' f g := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, GradedModuleCat.hom_add,
      LinearMap.add_apply, RightInduced.evalAtUnit_apply G V₁ 1, map_add]
  map_smul' c g := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, GradedModuleCat.hom_smul,
      LinearMap.smul_apply, RingHom.id_apply, RightInduced.evalAtUnit_apply G V₁ 1]
    -- Restriction of scalars preserves the inverse function on the head.
    exact (G.rightHeadCoordinate hn).symm.map_smul c (g.hom (RightInduced.atUnit G V₁ 1 v))

/-- The functional corresponding to a graded map reads its value at a letter with unit suffix. -/
@[simp] theorem firstLetterHomEquivRightDual_apply (g : G.firstLetterModule ⟶ Y₁) (v : V₁) :
    G.firstLetterHomEquivRightDual hn g v =
      (G.rightHeadCoordinate hn).symm (g.hom (RightInduced.atUnit G V₁ 1 v)) := by
  unfold firstLetterHomEquivRightDual
  -- Restricting scalars preserves the inverse function on the shifted head.
  exact congrArg (G.rightHeadCoordinate hn).symm (RightInduced.evalAtUnit_apply G V₁ 1 g v)

/-- The map corresponding to a functional evaluates a tensor by multiplying its value
by the suffix. -/
@[simp] theorem firstLetterHomEquivRightDual_symm_tmul (φ : D₁)
    (v : V₁) (a : A) :
    ((G.firstLetterHomEquivRightDual hn).symm φ).hom (BalancedTensorProduct.tmul k S₀ v a) =
      op a • G.rightHeadCoordinate hn (φ v) := by
  unfold firstLetterHomEquivRightDual
  -- The value at the letter is its head coordinate, unchanged by the degree-one shift.
  exact RightInduced.extendHom_tmul G V₁ 1 (letterValues G hn φ) (letterValues_mem G hn φ) v a

/-- The first diagonal right self-Ext is the right-linear dual of the degree-one bimodule. -/
def degreeOneRightDualEquivExt
    [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)] :
    D₁ ≃ₗ[k] Ext.{w} G.rightAugmentationModule Y₁ 1 :=
  (G.firstLetterHomEquivRightDual hn).symm.trans (G.firstLetterHomEquivExt hn)

/-- The representative on the actual positive ideal corresponding to a right-linear functional. -/
def letterRepresentative (φ : D₁) :
    G.rightPositiveIdealModule ⟶ Y₁ :=
  (G.firstPresentationHomEquiv hn _
    (G.rightAugmentationModule_shiftObj_piece_eq_bot hn 1)).symm
    ((G.firstLetterHomEquivRightDual hn).symm φ)

/-- The representative evaluates the functional on the degree-one component of the ideal. -/
theorem letterRepresentative_apply (φ : D₁) (x : G.rightPositiveIdealModule) :
    (G.letterRepresentative hn φ).hom x =
      G.rightHeadCoordinate hn (φ (G.rightPositiveIdealLetter x)) := by
  simp only [letterRepresentative, firstPresentationHomEquiv_symm_apply,
    G.rightPositiveIdealLift_apply hn (G.rightAugmentationModule_shiftObj_piece_eq_bot hn 1),
    RightInduced.evalAtUnit_apply G V₁ 1, RightInduced.atUnit_apply G V₁ 1,
    G.firstLetterHomEquivRightDual_symm_tmul hn φ, op_one, one_smul]

/-- Pulling the representative back to the induced term recovers the given map on letters. -/
@[simp] theorem firstPresentationMap_letterRepresentative
    (φ : D₁) :
    G.firstPresentationMap ≫ G.letterRepresentative hn φ =
      (G.firstLetterHomEquivRightDual hn).symm φ := by
  unfold letterRepresentative
  rw [← G.firstPresentationHomEquiv_apply hn]
  exact LinearEquiv.apply_symm_apply ..

/-- The right-dual coordinate represents the pushout of the regular augmentation extension. -/
theorem degreeOneRightDualEquivExt_apply
    [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (φ : D₁) :
    G.degreeOneRightDualEquivExt hn φ =
      G.rightAugmentationBoundary _ (G.letterRepresentative hn φ) := by
  unfold degreeOneRightDualEquivExt
  rw [LinearEquiv.trans_apply, ← G.firstPresentationMap_letterRepresentative hn,
    G.firstLetterHomEquivExt_comp hn]

/-- The functional of an extension reads its augmentation representative at each letter. -/
theorem degreeOneRightDualEquivExt_symm_apply
    [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (e : Ext.{w} G.rightAugmentationModule Y₁ 1) (v : V₁) :
    (G.degreeOneRightDualEquivExt hn).symm e v = (G.rightHeadCoordinate hn).symm
      (((G.rightAugmentationBoundaryEquiv _
        (G.rightAugmentationModule_shiftObj_piece_eq_bot hn 1 0 (by decide))).symm e).hom
          (G.firstPresentationMap.hom (RightInduced.atUnit G V₁ 1 v))) := by
  rw [degreeOneRightDualEquivExt, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    firstLetterHomEquivRightDual_apply, firstLetterHomEquivExt_symm_apply, GradedModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- The representative on a letter times a suffix has the expected ordered coefficient. -/
@[simp] theorem letterRepresentative_tmul
    (φ : D₁) (v : V₁) (a : A) :
    (G.letterRepresentative hn φ).hom
        (G.firstPresentationMap.hom (BalancedTensorProduct.tmul k S₀ v a)) =
      op a • G.rightHeadCoordinate hn (φ v) := by
  exact (congrArg (fun f : G.firstLetterModule ⟶ Y₁ => f.hom (BalancedTensorProduct.tmul k S₀ v a))
    (G.firstPresentationMap_letterRepresentative hn φ)).trans
      (G.firstLetterHomEquivRightDual_symm_tmul hn φ v a)

end TauCeti.InternalGrading
