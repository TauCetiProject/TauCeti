/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic

/-!
# Locally constant group-valued functions

For a quotient covering with discrete group, changes of local section take values
in the sheaf of locally constant functions with values in the group. No commutativity
or choice of topology on the group is needed.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace TopCat

variable (X : TopCat.{u}) (G : Type u) [Group G]

/-- The sheaf of groups of locally constant functions to `G`. -/
@[expose] def locallyConstantGrpSheaf : X.Sheaf GrpCat.{u} where
  obj :=
    { obj := fun U ↦ GrpCat.of (LocallyConstant U.unop G)
      map := fun i ↦ GrpCat.ofHom
        (LocallyConstant.comapMonoidHom ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩) }
  property := by
    apply CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat)
    let P := isLocallyConstantLocalPredicate (X := X) (fun _ ↦ id (α := G))
    refine (CategoryTheory.Presheaf.isSheaf_of_iso_iff
      (P := (subsheafToTypes P).obj) ?_).mp (subsheafToTypes P).property
    exact NatIso.ofComponents (fun U ↦ Equiv.toIso
      { toFun := fun f ↦ (⟨f.val, (isLocallyConstantLocalPredicate_pred _ _).mp f.property⟩ :
          LocallyConstant U.unop G)
        invFun := fun (f : LocallyConstant U.unop G) ↦
          ⟨f, (isLocallyConstantLocalPredicate_pred _ _).mpr f.isLocallyConstant⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

@[simp]
theorem locallyConstantGrpSheaf_obj_obj (U : (Opens X)ᵒᵖ) :
    (locallyConstantGrpSheaf X G).obj.obj U = GrpCat.of (LocallyConstant U.unop G) :=
  (rfl)

@[simp]
theorem locallyConstantGrpSheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : LocallyConstant U.unop G) :
    (locallyConstantGrpSheaf X G).obj.map i f =
      f.comap ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩ :=
  (rfl)

end TopCat
