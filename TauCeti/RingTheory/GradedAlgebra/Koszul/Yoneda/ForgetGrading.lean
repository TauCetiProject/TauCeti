/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Comparison
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Finite
import TauCeti.LinearAlgebra.FreeModule.RegularRightModule
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Generators

/-!
# Forgetting the grading for right Koszul Ext

Let `A` be a right Koszul algebra over a field. Suppose its degree-zero ring is
semisimple and its degree-one piece is finitely generated as a right module over that
ring. Then each stage of the canonical tower has finitely many generators
(`RightInduced.finite_generators`). For every graded target and homological degree,
`IsRightKoszul.gradedExtForget_rightAugmentationModule_bijective` identifies the sum of
the shifted graded Ext groups from the right augmentation module with ordinary right Ext
by dimension shifting.

For self-extensions, import the single-shift comparison in
`ExtEuler.Graded.ForgetGrading.Component` and apply
`GradedModuleCat.mapExt_toModuleCat_shiftObj_bijective_of_subsingleton_ne` with
`IsRightKoszul.subsingleton_ext` and the comparison below to retain only shift `n`.

See A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation
theory*, Section 2, for the use of diagonal Ext in Koszul duality. Adapted from the unpublished
KoszulForgetResolution by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory GradedModuleCat RightInduced
open scoped DegreeZeroRight

universe w w' u v

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
    {G : InternalGrading k A ℤ} [SetLike.GradedMonoid G.piece] (h : G.IsRightKoszul)
    [IsSemisimpleRing (G.piece 0)] [Module.Finite (G.piece 0)ᵐᵒᵖ (G.piece 1)]

local notation "S₀" => G.piece 0
local notation "K" => tower G h

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
  [HasExt.{w'} (ModuleCat.{u} Aᵐᵒᵖ)]

include h

/-- For a right Koszul algebra over a field with semisimple degree-zero ring and degree-one
piece finitely generated as a right module over it, forgetting the grading gives a bijection
from the sum over internal degrees of graded Ext from the right augmentation module to
ordinary Ext, for every graded target and every homological degree. -/
theorem IsRightKoszul.gradedExtForget_rightAugmentationModule_bijective
    (Y : GradedModuleCat.{u} G.opposite.piece) (n : ℕ) :
    Function.Bijective
      (gradedExtForget.{w, w'} G.opposite.piece G.rightAugmentationModule Y n) := by
  have allStages (j m : ℕ) :
      Function.Bijective (gradedExtForget.{w, w'} G.opposite.piece (K j).obj Y m) := by
    let := finite_generators G h j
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

end TauCeti.InternalGrading
