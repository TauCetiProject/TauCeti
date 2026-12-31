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
Both use `TauCeti.Almost.BasicSetup.almostZero_eq_isTorsionBySet` to apply the ideal results.

* `TauCeti.Almost.BasicSetup.almostZero_isClosedUnderLimitsOfShape` gives closure under limits,
  including products for discrete shapes.
* `TauCeti.Almost.BasicSetup.almostZero_isClosedUnderColimitsOfShape` gives closure under colimits,
  including coproducts for discrete shapes.

## References

* O. Gabber and L. Ramero, *Almost ring theory*, §2.4, Lemma 2.4.2.
-/

public section

universe u v

open CategoryTheory

namespace TauCeti.Almost.BasicSetup

variable {V : Type u} [CommRing V] (S : BasicSetup V)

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
