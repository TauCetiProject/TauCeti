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
the last arrow gives an extension from the last head to the middle head
shifted by one. The first arrow gives an extension from the middle head to
the first head shifted by one. Composing the last arrow class with the
shifted first arrow class gives a nonzero class of bidegree `(2, 2)`.

This is the specialization of the square-zero product in
`TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Product`.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.BoundLine

open CategoryTheory CategoryTheory.Abelian GradedModuleCat Truncation

universe u w
variable (k : Type u) [CommRing k]

/-- The category of graded right modules over the bound line. -/
abbrev rightModuleCat := Two.rightModuleCat k (LineQuiver 3)

variable [HasExt.{w} (rightModuleCat k)]

local notation "G" => arrowIdealQuotientGrading k (LineQuiver 3) 2
local notation "F" => GradedModuleCat.shiftFunctor
  (𝒜 := InternalGrading.piece (InternalGrading.opposite G)) 1

/-- The first arrow defines an extension of the middle head by the shifted first head. -/
abbrev firstArrowExtClass : Ext.{w} (rightHead k 2 middle) ((rightHead k 2 first).shiftObj 1) 1 :=
  Two.firstArrowExtClass k firstArrow

/-- The last arrow defines an extension of the last head by the shifted middle head. -/
abbrev lastArrowExtClass : Ext.{w} (rightHead k 2 last) ((rightHead k 2 middle).shiftObj 1) 1 :=
  Two.lastArrowExtClass k firstArrow lastArrow

/-- After shifting the first arrow class, its composition after the last is nonzero
in Ext degree two. -/
theorem lastArrowExtClass_comp_mapExactFunctor_ne_zero [Nontrivial k] :
    (lastArrowExtClass k).comp ((firstArrowExtClass k).mapExactFunctor (F))
      (rfl : 1 + 1 = 2) ≠ 0 :=
  Two.lastArrowExtClass_comp_mapExactFunctor_ne_zero k firstArrow lastArrow

/-- Combining the two internal shifts gives a nonzero extension from the last head
to the first head shifted by two, in Ext degree two. -/
theorem lastArrowExtClass_comp_mapExactFunctor_comp_mk₀_ne_zero [Nontrivial k] :
    let e := (shiftFunctorAddIso (G).opposite.piece 1 1).app (rightHead k 2 first)
    ((lastArrowExtClass k).comp ((firstArrowExtClass k).mapExactFunctor (F))
      (rfl : 1 + 1 = 2)).comp (Ext.mk₀ e.hom) (add_zero 2) ≠ 0 :=
  Two.lastArrowExtClass_comp_mapExactFunctor_comp_mk₀_ne_zero k firstArrow lastArrow

end TauCeti.PathAlgebra.BoundLine
