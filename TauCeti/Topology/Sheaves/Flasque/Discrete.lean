/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Flasque

/-!
# Sheaves on a discrete space are flasque

On a discrete space every open subset `U` has an open complement `W`, so the sections of a sheaf
over the whole space are the product of those over `U` and over `W`. If the sheaf takes values in a
category with zero morphisms, extension by zero is therefore a section of the restriction to `U`.

## Main results

* `TopCat.Presheaf.IsSheaf.isFlasque_of_discreteTopology`: a sheaf on a discrete space, with values
  in a category with zero morphisms, is flasque.
-/

public section

universe u v w

open CategoryTheory Limits TopologicalSpace

namespace TopCat.Presheaf

variable {X : TopCat.{u}}

/-- **Sheaves on a discrete space are flasque.** On a discrete space, every sheaf with values in a
category with zero morphisms is flasque: its restriction maps are epimorphisms. -/
theorem IsSheaf.isFlasque_of_discreteTopology [DiscreteTopology X] {C : Type v} [Category.{w} C]
    [HasZeroMorphisms C] {F : Presheaf C X} (hF : F.IsSheaf) : F.IsFlasque where
  epi {V U} i := by
    -- `F(U ⊔ W)` is the product of `F(U)` and `F(W)`, for the complement `W` of `U`
    let W : Opens X := ⟨(U.unop : Set X)ᶜ, isOpen_discrete _⟩
    have hUW : U.unop ⊓ W = ⊥ := Opens.ext (Set.inter_compl_self _)
    have hVUW : V.unop ≤ U.unop ⊔ W := fun x _ ↦ em (x ∈ U.unop)
    have hprod := Sheaf.isProductOfDisjoint ⟨F, hF⟩ U.unop W hUW
    refine (SplitEpi.mk (BinaryFan.IsLimit.lift hprod (𝟙 _) 0 ≫ F.map (homOfLE hVUW).op) ?_).epi
    rw [Category.assoc, ← F.map_comp, Subsingleton.elim ((homOfLE hVUW).op ≫ i)
      (homOfLE le_sup_left).op]
    exact BinaryFan.IsLimit.lift_fst hprod _ _

end TopCat.Presheaf
