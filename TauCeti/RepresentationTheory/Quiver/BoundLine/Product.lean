/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.BoundLine.Coordinates
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Product

/-!
# A nonzero shifted Yoneda product for the bound line

In the quotient of the oriented line `1 → 2 → 3` by its path of length two,
each arrow gives an extension of the vertex augmentation module at its
target by the shifted vertex augmentation module at its source. Composing
the last arrow class with the shifted first arrow class gives a nonzero
class of bidegree `(2, 2)`.

This specializes the product modulo the square of the arrow ideal from
`TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Product`.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.BoundLine

open CategoryTheory CategoryTheory.Abelian GradedModuleCat Truncation

universe u w
variable (k : Type u) [CommRing k]

/-- The category of graded right modules over the bound line. -/
abbrev gradedRightModuleCat := Truncation.gradedRightModuleCat k (LineQuiver 3) 2

variable [HasExt.{w} (gradedRightModuleCat k)]

local notation "G" => arrowIdealQuotientGrading k (LineQuiver 3) 2
local notation "F" => GradedModuleCat.shiftFunctor
  (𝒜 := InternalGrading.piece (InternalGrading.opposite G)) 1

/-- The extension from the middle to the shifted first vertex augmentation module. -/
abbrev firstArrowExtClass :
    Ext.{w} (rightVertexAugmentationModule k 2 middle)
      ((rightVertexAugmentationModule k 2 first).shiftObj 1) 1 :=
  Two.arrowExtClass k firstArrow

/-- The extension from the last to the shifted middle vertex augmentation module. -/
abbrev lastArrowExtClass :
    Ext.{w} (rightVertexAugmentationModule k 2 last)
      ((rightVertexAugmentationModule k 2 middle).shiftObj 1) 1 :=
  Two.arrowExtClass k lastArrow

/-- After shifting the first arrow class, its composition after the last is nonzero
in Ext degree two. -/
theorem lastArrowExtClass_comp_mapExactFunctor_ne_zero [Nontrivial k] :
    (lastArrowExtClass k).comp ((firstArrowExtClass k).mapExactFunctor (F))
      (rfl : 1 + 1 = 2) ≠ 0 :=
  Two.arrowExtClass_comp_mapExactFunctor_ne_zero k firstArrow lastArrow

/-- Combining the internal shifts gives a nonzero degree-two extension from the last
vertex augmentation module to the first vertex augmentation module shifted by two. -/
theorem lastArrowExtClass_comp_mapExactFunctor_comp_mk₀_ne_zero [Nontrivial k] :
    let e := (shiftFunctorAddIso (G).opposite.piece 1 1).app
      (rightVertexAugmentationModule k 2 first)
    ((lastArrowExtClass k).comp ((firstArrowExtClass k).mapExactFunctor (F))
      (rfl : 1 + 1 = 2)).comp (Ext.mk₀ e.hom) (add_zero 2) ≠ 0 :=
  Two.arrowExtClass_comp_mapExactFunctor_comp_mk₀_ne_zero k firstArrow lastArrow

end TauCeti.PathAlgebra.BoundLine
