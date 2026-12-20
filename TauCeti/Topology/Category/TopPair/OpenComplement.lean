/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Category.TopPair

/-!
# The complement-pair functor of opens

An open set in a topological space defines the pair consisting of the ambient space and
the complement of the open set. Inclusions of opens induce maps of pairs in the reverse
direction. This functor is used to form presheaves of relative chains.

## References

* Adapted from [HodgeConjecture, Chain.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Sheaf/Chain.lean).
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace TopCat

variable (X : TopCat.{u})

/-- The functor assigning to an open set the pair consisting of the space and its complement.
Restriction along an inclusion of opens is the map induced by inclusion of their complements. -/
def openComplementPairFunctor : (Opens X)ᵒᵖ ⥤ TopPair.{u} where
  obj U := TopPair.ofSubset (X := X) (U.unop : Set X)ᶜ
  map i := TopPair.ofSubsetMap (𝟙 X) fun _ hx ↦ Set.compl_subset_compl.mpr i.unop.le hx
  map_id U := TopPair.ofSubsetMap_id _
  map_comp i j := by
    symm
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)

/-- The pair assigned to an open set consists of the ambient space and its complement. -/
@[simp] lemma openComplementPairFunctor_obj (U : (Opens X)ᵒᵖ) :
    (X.openComplementPairFunctor).obj U = TopPair.ofSubset (X := X) (U.unop : Set X)ᶜ := (rfl)

/-- Restriction is induced by the identity ambient map and the inclusion of complements. -/
@[simp] lemma openComplementPairFunctor_map {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    (X.openComplementPairFunctor).map i =
      eqToHom (X.openComplementPairFunctor_obj U) ≫
        TopPair.ofSubsetMap (𝟙 X) (fun _ hx ↦ Set.compl_subset_compl.mpr i.unop.le hx) ≫
        eqToHom (X.openComplementPairFunctor_obj V).symm := (rfl)

end TopCat
