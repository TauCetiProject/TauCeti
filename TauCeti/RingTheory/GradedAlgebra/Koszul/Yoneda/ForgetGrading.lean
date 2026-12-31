/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Component
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.LastLetter
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Generators
import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.RightDual

/-!
# Forgetting the grading for right Koszul Ext

For semisimple degree zero the canonical syzygy generators are finite if the degree-one
piece is finite over degree zero on the right. Dimension shifting along this resolution
then identifies ordinary right Ext from the augmentation with the sum of its shifted
graded Ext groups. For self-extensions, apply
`GradedModuleCat.mapExt_shiftObj_bijective_of_subsingleton_ne` with
`IsRightKoszul.subsingleton_ext` and the comparison below to retain only shift `n`.

See A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation
theory*, Section 2, for the use of diagonal Ext in Koszul duality. Adapted from the unpublished
KoszulStrandFinite and KoszulForgetResolution by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open MulOpposite CategoryTheory CategoryTheory.Abelian GradedModuleCat BalancedTensorProduct
open scoped DegreeZeroRight

universe w w' u v

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

section

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece] (h : G.IsRightKoszul)
    [IsSemisimpleRing (G.piece 0)] [Module.Finite (G.piece 0)ᵐᵒᵖ (G.piece 1)]

local notation "S₀" => G.piece 0
local notation "K" => tower G h

private theorem finite_generators (n : ℕ) : Module.Finite S₀ᵐᵒᵖ ((K n).generators G) := by
  induction n with
  | zero =>
    let e : S₀ᵐᵒᵖ ≃ₗ[S₀ᵐᵒᵖ] (K 0).obj :=
      (opAddEquiv.symm.trans (G.rightHeadCoordinate h.piece_eq_bot_of_neg).toAddEquiv)
        |>.toLinearEquiv (fun s a => G.rightHeadCoordinate_mul h.piece_eq_bot_of_neg a.unop s.unop)
    let := Module.Finite.equiv e
    exact Module.Finite.of_injective ((K 0).generators G).subtype Subtype.val_injective
  | succ n ih =>
    let := BalancedTensorProduct.finite_right (k := k) (S := S₀) (T := S₀ᵐᵒᵖ)
      (W := (K n).generators G) (N := G.piece 1)
    exact Module.Finite.of_injective (lastLetter G h n) (lastLetter_injective G h n)

end

section

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece] (h : G.IsRightKoszul)
    [IsSemisimpleRing (G.piece 0)] [Module.Finite (G.piece 0)ᵐᵒᵖ (G.piece 1)]

local notation "S₀" => G.piece 0
local notation "K" => tower G h

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
  [HasExt.{w'} (ModuleCat.{u} Aᵐᵒᵖ)]

include h

/-- Forgetting the sum over internal degrees is bijective for the right augmentation module
in every homological degree and for every graded target. -/
theorem gradedExtForget_bijective_of_rightKoszul
    (Y : GradedModuleCat.{u} G.opposite.piece) (n : ℕ) :
    Function.Bijective
      (gradedExtForget.{w, w'} G.opposite.piece G.rightAugmentationModule Y n) := by
  have allStages (j m : ℕ) :
      Function.Bijective (gradedExtForget.{w, w'} G.opposite.piece (K j).obj Y m) := by
    let := finite_generators G h j
    let e : Aᵐᵒᵖ ≃ₗ[Aᵐᵒᵖ] A := opAddEquiv.symm.toLinearEquiv (fun _ _ => rfl)
    let := Module.Finite.equiv e
    let : Module.Finite Aᵐᵒᵖ ((K j).induced G) :=
      BalancedTensorProduct.finite_right (k := k) (S := S₀) (T := Aᵐᵒᵖ)
        (W := (K j).generators G) (N := A)
    induction m generalizing j with
    | zero =>
      let := Module.Finite.of_surjective ((K j).cover G).hom
        ((GradedModuleCat.epi_iff_surjective _).mp ((K j).cover_epi G))
      rw [gradedExtForget_zero]
      exact (gradedExtZeroForgetEquiv _ _ _).bijective
    | succ m ih =>
      let : Module.Projective Aᵐᵒᵖ ((K j).induced G) :=
        ModuleCat.projective_of_module_projective (toModuleCat.obj ((K j).induced G))
      exact gradedExtForget_bijective_of_shortExact ((K j).shortExact G) Y m (ih (j + 1))
        (gradedExtForget_bijective_of_projective ((K j).induced G) Y m).surjective
  exact allStages 0 n

end

end TauCeti.InternalGrading.RightInduced
