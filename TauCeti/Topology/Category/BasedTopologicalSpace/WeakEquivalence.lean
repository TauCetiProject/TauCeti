/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace
public import TauCeti.Topology.Category.TopCat.WeakEquivalence

/-!
# Weak homotopy equivalences of based spaces

The based maps which are weak homotopy equivalences form a class
`TauCeti.BasedTopologicalSpace.weakEquivalences` of morphisms of the category of based spaces, the
inverse image of the class `TauCeti.TopCat.weakEquivalences` under the functor forgetting the
basepoint. It has the two out of three property.

It induces the class `TauCeti.PointedHomotopyCat.weakEquivalences` of morphisms of the pointed
homotopy category; see the module
`TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.WeakEquivalence`.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.BasedTopologicalSpace

/-- The class of the based maps which are **weak homotopy equivalences**. -/
def weakEquivalences : MorphismProperty BasedTopologicalSpace.{u} :=
  TopCat.weakEquivalences.inverseImage (toTopPair ⋙ TopPair.proj₁)

@[simp]
lemma weakEquivalences_iff {X Y : BasedTopologicalSpace.{u}} {f : X ⟶ Y} :
    weakEquivalences f ↔ f.toContinuousMap.IsWeakHomotopyEquivalence :=
  TopCat.mem_weakEquivalences_iff _

instance : weakEquivalences.{u}.HasTwoOutOfThreeProperty :=
  inferInstanceAs (TopCat.weakEquivalences.inverseImage _).HasTwoOutOfThreeProperty

instance : weakEquivalences.{u}.IsMultiplicative :=
  inferInstanceAs (TopCat.weakEquivalences.inverseImage _).IsMultiplicative

instance : weakEquivalences.{u}.RespectsIso :=
  inferInstanceAs (TopCat.weakEquivalences.inverseImage _).RespectsIso

end TauCeti.BasedTopologicalSpace
