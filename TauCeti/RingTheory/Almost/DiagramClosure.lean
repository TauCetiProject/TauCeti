/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.BasicSetup
import TauCeti.Algebra.Category.ModuleCat.Annihilated

/-!
# Limits and colimits of almost zero modules

For a basic setup `S` over a commutative ring `V` and any category `J`, the following instances
give closure of the almost zero modules in `ModuleCat V` under diagrams of shape `J`.

* `TauCeti.Almost.BasicSetup.almostZero_isClosedUnderLimitsOfShape` gives closure under limits,
  including products for discrete shapes.
* `TauCeti.Almost.BasicSetup.almostZero_isClosedUnderColimitsOfShape` gives closure under colimits,
  including coproducts for discrete shapes.

## References

* O. Gabber and L. Ramero, *Almost ring theory*, §2.4, Lemma 2.4.2.
* The reduction to ideal torsion follows `TauCeti.Almost.BasicSetup.almostZero_isSerreClass`.
-/

public section

universe u v

open CategoryTheory

namespace TauCeti.Almost.BasicSetup

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- Rewrite the object property once to apply both ideal closure theorems. -/
private theorem almostZero_eq_isTorsionBySet :
    (S.almostZero : ObjectProperty (ModuleCat.{v} V)) =
      fun M : ModuleCat.{v} V ↦ Module.IsTorsionBySet V M (S.ideal : Set V) :=
  funext fun M ↦ propext ((S.almostZero_iff M).trans isAlmostZero_iff_isTorsionBySet)

/-- A limit of almost zero modules is almost zero for any diagram shape. -/
instance almostZero_isClosedUnderLimitsOfShape (J : Type*) [Category* J] :
    (S.almostZero : ObjectProperty (ModuleCat.{v} V)).IsClosedUnderLimitsOfShape J := by
  rw [S.almostZero_eq_isTorsionBySet]
  exact S.ideal.isClosedUnderLimitsOfShape_isTorsionBySet J

/-- A colimit of almost zero modules is almost zero for any diagram shape. -/
instance almostZero_isClosedUnderColimitsOfShape (J : Type*) [Category* J] :
    (S.almostZero : ObjectProperty (ModuleCat.{v} V)).IsClosedUnderColimitsOfShape J := by
  rw [S.almostZero_eq_isTorsionBySet]
  exact S.ideal.isClosedUnderColimitsOfShape_isTorsionBySet J

end TauCeti.Almost.BasicSetup
