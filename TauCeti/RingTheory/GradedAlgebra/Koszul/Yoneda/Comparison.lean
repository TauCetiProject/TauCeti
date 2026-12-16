/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Two
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Square
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The degree-two component of the right quadratic dual

Suppose the grading is nonnegative and the letters generate the positive right ideal.
If the letters are finite projective on the right over a right self-injective degree-zero
algebra, every diagonal two-extension is a sum of Yoneda products. The balanced square modulo the
quadratic orthogonal therefore identifies the second length component of the right
quadratic dual with the second diagonal graded Ext group. We transport the target by
the canonical isomorphism from two successive internal shifts to a single shift by two.

Adapted from an unpublished formalization by The Tau Ceti contributors, following the
degree-two part of Beilinson, Ginzburg and Soergel, *Koszul duality patterns in
representation theory*, Theorem 2.10.1, with right modules.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian GradedModuleCat RelativeQuadraticAlgebra
open scoped FirstLetter BimoduleRightDual

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm firstLetterRightModule
  firstLetterRightTower
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V₁" => G.piece 1
local notation "D₁" => BimoduleRightDual S₀ V₁
local notation "H" => G.rightAugmentationModule
local notation "F" => CategoryTheory.Equivalence.functor (GradedModuleCat.shift G.opposite.piece)
local notation "Y" => CategoryTheory.Functor.obj F (G.rightAugmentationModule.shiftObj 1)
local notation "U" => BalancedTensorProduct k S₀ D₁ D₁
local notation "P" => orthogonal G.degreeTwoRelations
local notation "σ" => Iso.app (shiftFunctorAddIso G.opposite.piece 1 1) H

variable (hn : ∀ p < 0, G.piece p = ⊥)
    [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)] [Epi G.firstPresentationMap]
    [Module.Finite (G.piece 0)ᵐᵒᵖ (G.piece 1)] [Module.Projective (G.piece 0)ᵐᵒᵖ (G.piece 1)]
    [Module.Injective (G.piece 0)ᵐᵒᵖ (G.piece 0)]

/-- Every second diagonal class is a sum of ordered products of first extensions. -/
theorem rightYonedaSquare_surjective : Function.Surjective (G.rightYonedaSquare hn) := by
  intro x
  obtain ⟨z, hz⟩ := dualTensorRestriction_surjective G.degreeTwoRelations
    ((G.relationDualEquivExt hn).symm x)
  exact ⟨z, (G.relationDualEquivExt hn).symm.injective
    ((G.relationDualEquivExt_symm_rightYonedaSquare hn z).trans hz)⟩

/-- Presentation of the second diagonal Ext group by the orthogonal relations, keeping
the two successive shifts so that the image of a tensor is a composition. -/
def rightYonedaSquareQuotientEquiv :
    (U ⧸ (rightRelations P).restrictScalars k) ≃ₗ[k] Ext.{w} H Y 2 :=
  (Submodule.quotEquivOfEq _ _ (G.ker_rightYonedaSquare hn).symm).trans
    ((G.rightYonedaSquare hn).quotKerEquivOfSurjective (G.rightYonedaSquare_surjective hn))

/-- Passing to the quotient preserves the class of every tensor. -/
@[simp↓] theorem rightYonedaSquareQuotientEquiv_mk (z : U) :
    G.rightYonedaSquareQuotientEquiv hn (Submodule.Quotient.mk z) = G.rightYonedaSquare hn z := by
  rw [rightYonedaSquareQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The inverse comparison takes the class of a sum of products to the class of the tensor. -/
@[simp↓] theorem rightYonedaSquareQuotientEquiv_symm_rightYonedaSquare (z : U) :
    (G.rightYonedaSquareQuotientEquiv hn).symm (G.rightYonedaSquare hn z) =
      Submodule.Quotient.mk z := by
  rw [LinearEquiv.symm_apply_eq, G.rightYonedaSquareQuotientEquiv_mk]

/-- Length two of the right quadratic dual of the canonical cover computes the diagonal
graded two-extensions of the right augmentation module. -/
def rightQuadraticDualTwoEquivExt :
    lengthPiece P 2 ≃ₗ[k] Ext.{w} H (G.rightAugmentationModule.shiftObj 2) 2 :=
  (squareQuotientEquiv P).symm.trans <| (G.rightYonedaSquareQuotientEquiv hn).trans
    (extLinearEquivOfIso k (Iso.refl _) σ 2)

/-- On the class of any tensor, the comparison transports the entire sum of products
along the canonical isomorphism of shifts. -/
@[simp] theorem rightQuadraticDualTwoEquivExt_squareQuotientEquiv_mk (z : U) :
    G.rightQuadraticDualTwoEquivExt hn (squareQuotientEquiv P (Submodule.Quotient.mk z)) =
      (G.rightYonedaSquare hn z).comp (Ext.mk₀ (σ).hom) (add_zero 2) := by
  rw [rightQuadraticDualTwoEquivExt, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  -- The shift isomorphism uses the composite shift functor on the source and shift by 1 + 1
  -- on the target, which compute to the successive shifts and the shift by 2 here.
  erw [LinearEquiv.trans_apply, G.rightYonedaSquareQuotientEquiv_mk, extLinearEquivOfIso_apply,
    Iso.refl_inv, Ext.mk₀_id_comp]
  rfl

/-- The comparison sends a product of dual letters to Yoneda composition in the same
multiplication order, followed by the canonical identification of the target shifts. -/
@[simp] theorem rightQuadraticDualTwoEquivExt_mul (ψ φ : D₁)
    (h : ι P ψ * ι P φ ∈ lengthPiece P 2) :
    G.rightQuadraticDualTwoEquivExt hn ⟨ι P ψ * ι P φ, h⟩ =
      ((G.degreeOneRightDualEquivExt hn φ).comp
        ((G.degreeOneRightDualEquivExt hn ψ).mapExactFunctor F) rfl).comp
          (Ext.mk₀ (σ).hom) (add_zero 2) := by
  rw [← (squareQuotientEquiv P).apply_symm_apply ⟨ι P ψ * ι P φ, h⟩,
    squareQuotientEquiv_symm_mul, G.rightQuadraticDualTwoEquivExt_squareQuotientEquiv_mk hn,
    G.rightYonedaSquare_tmul]

end TauCeti.InternalGrading
