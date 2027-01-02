/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.One
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Kernel
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# Right-linear functionals as degree-one Yoneda classes

Evaluation at letters with unit suffix identifies maps from the induced degree-one module
to the shifted regular head with right-linear functionals on the letters. The augmentation
boundary sends these functionals to actual first extensions.

For a nonnegatively graded algebra, the degree-zero ring `A₀` is right-linearly
equivalent to the augmentation head. Write `W₀` for its degree-zero piece.
Absorbing the coefficient identifies `W₀ ⊗ A₁` with `A₁`, and hence the degree-one
generators of the first syzygy with `A₁`. These coordinates let us read words and
dual letters in the syzygy tower.

This module is adapted from earlier unpublished formalizations by The Tau Ceti contributors,
including KoszulInducedUnits for the head and first-letter coordinates.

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

private def headCoordinateGround : S₀ ≃ₗ[k] G.rightAugmentationModule :=
  ((opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ).ofSubmodules _ _ (G.opposite_piece 0).symm).trans
    ((gradeZeroEquivGradedPositiveMulQuotientOne (𝒜 := G.opposite.piece)
      (G.opposite_piece_eq_bot_of_neg hn)).restrictScalars k)

/-- Right-linear coordinates on the regular augmentation module. -/
def rightHeadCoordinateRight : S₀ ≃ₗ[S₀ᵐᵒᵖ] G.rightAugmentationModule := by
  refine (G.headCoordinateGround hn).toAddEquiv.toLinearEquiv fun s a => ?_
  have hq (b : S₀) : (G.headCoordinateGround hn).toAddEquiv b = gradedPositiveMulQuotientMk
      (SetLike.one_mem_graded G.opposite.piece) ⟨op b.val, by simp⟩ :=
    gradeZeroEquivGradedPositiveMulQuotientOne_apply _ _
  rw [MulOpposite.smul_eq_mul_unop, hq, DegreeZeroRight.rightBaseModule_smul, hq, ← map_smul]
  apply congrArg (gradedPositiveMulQuotientMk (SetLike.one_mem_graded G.opposite.piece))
  apply Subtype.ext
  simp only [Submodule.coe_smul, smul_eq_mul, SetLike.GradeZero.coe_mul, op_mul]

/-- The right-linear coordinate maps a degree-zero element to its class in the head. -/
@[simp] theorem rightHeadCoordinateRight_apply (s : S₀) :
    G.rightHeadCoordinateRight hn s = gradedPositiveMulQuotientMk
      (SetLike.one_mem_graded G.opposite.piece) ⟨op s.val, by simp⟩ := by
  -- Adding right linearity preserves the underlying grade-zero quotient map.
  exact gradeZeroEquivGradedPositiveMulQuotientOne_apply _ _

/-- Ground-linear coordinates in the head shifted to degree one. Shifting fixes the carrier. -/
abbrev rightHeadCoordinate : S₀ ≃ₗ[k] Y₁ := (G.rightHeadCoordinateRight hn).restrictScalars k

/-- A head coordinate is represented by its degree-zero element of the regular module. -/
theorem rightHeadCoordinate_apply (s : S₀) :
    G.rightHeadCoordinate hn s = gradedPositiveMulQuotientMk
      (SetLike.one_mem_graded G.opposite.piece) ⟨op s.val, by simp⟩ := by
  -- Neither restriction of scalars nor shifting changes the underlying evaluation.
  exact G.rightHeadCoordinateRight_apply hn s

/-- Right multiplication in degree zero agrees with its action on the head coordinates. -/
theorem rightHeadCoordinate_mul (a s : S₀) :
    G.rightHeadCoordinate hn (a * s) = op s.val • G.rightHeadCoordinate hn a := by
  exact (G.rightHeadCoordinateRight hn).map_smul (op s) a

-- Keep the expanded quotient carrier of `LinearEquiv.symm` out of the simplifier's lookup key.
/-- The inverse head coordinate takes the degree-zero component of any quotient representative. -/
@[simp] theorem rightHeadCoordinateRight_symm_apply (a : A) :
    (LinearEquiv.symm (M₂ := no_index _) (G.rightHeadCoordinateRight hn))
      (gradedPositiveMulQuotientMk (SetLike.one_mem_graded G.opposite.piece) ⟨op a, by simp⟩) =
      homogeneousProj G.piece 0 a := by
  let h₁ := SetLike.one_mem_graded G.opposite.piece
  let q := gradedPositiveMulQuotientMk h₁
  let x : (Ideal.span {(1 : Aᵐᵒᵖ)} : Ideal Aᵐᵒᵖ) := ⟨op a, by simp⟩
  let s := (G.rightHeadCoordinateRight hn).symm (q x)
  let y : (Ideal.span {(1 : Aᵐᵒᵖ)} : Ideal Aᵐᵒᵖ) := ⟨op s.val, by simp⟩
  have hq : q x = q y := ((G.rightHeadCoordinateRight hn).apply_symm_apply (q x)).symm.trans
    (G.rightHeadCoordinateRight_apply hn s)
  have hzero : q (x - y) = 0 := by rw [map_sub, hq, sub_self]
  have hmem := (gradedPositiveMulQuotientMk_eq_zero_iff h₁ (x - y)).1 hzero
  have h := decompose_eq_zero_of_mem_gradedPositiveMulIdeal (G.opposite_piece_eq_bot_of_neg hn)
    hmem le_rfl
  have hs : (decompose G.piece a 0 : A) = (s : A) := by
    have h' := (G.unop_decompose_opposite 0 (↑(x - y) : Aᵐᵒᵖ)).symm.trans
      (congrArg MulOpposite.unop h)
    simp only [x, y, Submodule.coe_sub, unop_zero] at h'
    have hsub : MulOpposite.unop (op a - op (s : A)) = a - s :=
      MulOpposite.unop_sub (op a) (op (s : A))
    rwa [hsub, decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
      decompose_of_mem_same G.piece s.prop, sub_eq_zero] at h'
  rw [homogeneousProj_apply]
  exact Subtype.ext hs.symm

namespace RightInduced

open BalancedTensorProduct

attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "V" => G.piece 1
local notation "H" => G.rightAugmentationModule
local notation "W₀" => rightPiece G H 0

-- The shift in rightHeadCoordinate preserves the underlying module and its scalar action.
/-- The right-linear equivalence from `A₀` to the degree-zero piece of the right augmentation
module, sending each element to its class. -/
def baseGenerator : S₀ ≃ₗ[S₀ᵐᵒᵖ] W₀ := by
  have htop : W₀ = ⊤ := by
    apply top_unique
    intro x _
    rw [mem_rightPiece,
      piece_eq_top_of_concentrated (fun _ => G.rightAugmentationModule_piece_eq_bot hn)]
    exact Submodule.mem_top
  exact (G.rightHeadCoordinateRight hn).trans (LinearEquiv.ofTop W₀ htop).symm

@[simp] theorem baseGenerator_val (s : S₀) :
    (baseGenerator G hn s).val = G.rightHeadCoordinate hn s := (rfl)

@[simp] theorem baseGenerator_symm_apply (x : W₀) :
    (baseGenerator G hn).symm x = (G.rightHeadCoordinate hn).symm x.val := (rfl)

/-- Absorb the initial coefficient into a single letter, preserving the right action. -/
def oneWordEquivLetter : BalancedTensorProduct k S₀ W₀ V ≃ₗ[S₀ᵐᵒᵖ] V := by
  let f := (baseGenerator G hn).symm.restrictScalars k
  let g := LinearEquiv.refl k V
  have hf : ∀ (s : S₀) x, f (op s • x) = op s • f x :=
    fun s x => (baseGenerator G hn).symm.map_smul (op s) x
  let e := BalancedTensorProduct.congr (A := S₀) (M := W₀) (M' := S₀) f g hf (fun _ _ => rfl)
  refine (e.trans (lid k S₀ V)).toAddEquiv.toLinearEquiv fun b z => ?_
  exact (congrArg (lid k S₀ V) (congr_smul_right S₀ᵐᵒᵖ
    (A := S₀) (M := W₀) (M' := S₀) f g hf (fun _ _ => rfl) (fun _ _ => rfl) b z)).trans
      (lid_smul_right k S₀ V S₀ᵐᵒᵖ b (e z))

/-- Absorbing the coefficient first changes to the regular module and then uses the left unit. -/
theorem oneWordEquivLetter_apply (z : BalancedTensorProduct k S₀ W₀ V) :
    oneWordEquivLetter G hn z =
      lid k S₀ V (rTensor k V (baseGenerator G hn).symm.toLinearMap z) := by
  -- The second factor in the tensor congruence is the identity.
  rw [rTensor_eq_map]
  exact congrArg (lid k S₀ V) (BalancedTensorProduct.congr_apply (A := S₀) (M := W₀) (M' := S₀)
    ((baseGenerator G hn).symm.restrictScalars k) (LinearEquiv.refl k V)
    (fun s y => (baseGenerator G hn).symm.map_smul (op s) y) (fun _ _ => rfl) z)

/-- The coefficient acts on the left of the first letter. -/
@[simp] theorem oneWordEquivLetter_tmul (x : W₀) (v : V) :
    oneWordEquivLetter G hn (tmul k S₀ x v) = (baseGenerator G hn).symm x • v := by
  rw [oneWordEquivLetter_apply, rTensor_tmul, lid_tmul, LinearEquiv.coe_toLinearMap]

/-- A bare letter corresponds to the unit coefficient tensored with that letter. -/
@[simp] theorem oneWordEquivLetter_symm_apply (v : V) :
    (oneWordEquivLetter G hn).symm v = tmul k S₀ (baseGenerator G hn 1) v := by
  rw [LinearEquiv.symm_apply_eq, oneWordEquivLetter_tmul, LinearEquiv.symm_apply_apply, one_smul]

local notation "K" => kernelObj (cover G H 0)

/-- Every positive suffix kills the degree-zero part of the regular head. -/
theorem ker_strandAction_head {t : ℤ} (ht : 0 < t) : (strandAction G H 0 t).ker = ⊤ := by
  refine top_unique fun z _ => LinearMap.mem_ker.2 ?_
  have hz := strandAction_mem G H 0 t z
  rw [zero_add] at hz
  obtain ⟨x, hx, he⟩ := (mem_gradedPositiveMulQuotient_piece_iff
    (SetLike.one_mem_graded G.opposite.piece)).1 hz
  rw [← he, gradedPositiveMulQuotientMk_eq_zero_iff]
  simpa only [mul_one] using mul_mem_gradedPositiveMulIdeal G.opposite.piece (e := 1) ht hx

/-- Identify the degree-one generators of the first augmentation kernel with the letters. -/
def oneGeneratorEquivLetter : rightPiece G K 1 ≃ₗ[S₀ᵐᵒᵖ] V :=
  (kernelStrandEquiv G H 0 1).symm.trans
    ((LinearEquiv.ofTop _ (ker_strandAction_head G (t := 1) zero_lt_one)).trans
      (oneWordEquivLetter G hn))

/-- Read a kernel element as a tensor in `W₀ ⊗ A₁` and absorb its coefficient into the letter. -/
theorem oneGeneratorEquivLetter_apply (x : rightPiece G K 1) :
    oneGeneratorEquivLetter G hn x =
      oneWordEquivLetter G hn ((kernelStrandEquiv G H 0 1).symm x).val := (rfl)

/-- A bare generator has the regular unit as coefficient. -/
@[simp] theorem kernelStrandEquiv_symm_oneGeneratorEquivLetter_symm (v : V) :
    ((kernelStrandEquiv G H 0 1).symm ((oneGeneratorEquivLetter G hn).symm v)).val =
      tmul k S₀ (baseGenerator G hn 1) v := by
  rw [← oneWordEquivLetter_symm_apply]
  apply (oneWordEquivLetter G hn).injective
  rw [← oneGeneratorEquivLetter_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end RightInduced

private def letterValues (φ : D₁) : V₁ →ₗ[S₀ᵐᵒᵖ] Y₁ :=
  (G.rightHeadCoordinateRight hn).toLinearMap.comp φ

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
    exact (G.rightHeadCoordinate hn).apply_symm_apply _
  right_inv φ := by
    apply LinearMap.ext
    intro v
    dsimp only
    rw [RightInduced.evalAtUnit_extendHom G V₁ 1]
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
  exact congrArg (G.rightHeadCoordinate hn).symm (RightInduced.evalAtUnit_apply G V₁ 1 g v)

/-- The map corresponding to a functional evaluates a tensor by multiplying its value
by the suffix. -/
@[simp] theorem firstLetterHomEquivRightDual_symm_tmul (φ : D₁)
    (v : V₁) (a : A) :
    ((G.firstLetterHomEquivRightDual hn).symm φ).hom (BalancedTensorProduct.tmul k S₀ v a) =
      op a • G.rightHeadCoordinate hn (φ v) := by
  unfold firstLetterHomEquivRightDual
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
