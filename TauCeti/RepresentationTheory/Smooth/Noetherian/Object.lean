/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import TauCeti.RepresentationTheory.Smooth.Category
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.CategoryTheory.Subobject.Equivalence
import TauCeti.CategoryTheory.Subobject.FullSubcategory
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Smooth.Abelian

/-!
# Noetherian objects of the category of smooth representations

A subrepresentation of a smooth representation is smooth. So the categorical subobjects of an object
`V` of `SmoothRep A G` are its subobjects in the category of all representations, and these
correspond to the submodules of `V` over the group algebra `A[G]`. Hence `V` is a Noetherian object
of `SmoothRep A G` exactly when it is a Noetherian `A[G]`-module; every subrepresentation of `V` is
then finitely generated.

No hypothesis on the topology of `G` is needed. In particular the category `SmoothRep A G` need not
be abelian.

## Main results

* `TauCeti.SmoothRep.isNoetherianObject_iff_isNoetherian_asModule`: the Noetherian objects of
  `SmoothRep A G` are the smooth representations that are Noetherian over `A[G]`.
* `TauCeti.SmoothRep.isNoetherianObject_of_isNoetherian`: a smooth representation on a Noetherian
  `A`-module is a Noetherian object.
-/

public section

open CategoryTheory Representation
open scoped MonoidAlgebra

universe u v w

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- **The Noetherian objects of the category of smooth representations** are the smooth
representations that are Noetherian as modules over the group algebra. -/
theorem isNoetherianObject_iff_isNoetherian_asModule (V : SmoothRep.{w} A G) :
    IsNoetherianObject V ↔ IsNoetherian A[G] V.obj.ρ.asModule := by
  rw [isNoetherianObject_iff_of_orderIso (((isSmoothProperty A G).subobjectOrderIso V).trans
    (_root_.Rep.equivalenceModuleMonoidAlgebra.symm.subobjectOrderIsoSubmodule V.obj)),
    isNoetherian_iff]
  -- The equivalence sends a representation to its module over the group algebra, by definition.
  exact Iff.rfl

/-- A smooth representation on a Noetherian `A`-module is a Noetherian object of the category of
smooth representations. -/
instance isNoetherianObject_of_isNoetherian (V : SmoothRep.{w} A G) [IsNoetherian A V.obj] :
    IsNoetherianObject V :=
  (isNoetherianObject_iff_isNoetherian_asModule V).2 inferInstance

end TauCeti.SmoothRep
