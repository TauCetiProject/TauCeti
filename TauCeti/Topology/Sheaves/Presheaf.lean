/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.CategoryTheory.Thin

/-!
# Compatible families and binary gluing of presheaf sections

A family of sections over opens is compatible as soon as any two of its sections are restrictions
of a common section, and two sections of a sheaf, valued in a concrete category whose forgetful
functor preserves pullbacks, that agree on the intersection of their domains glue to a unique
section over the union.

Since the category of opens is thin, the restriction maps themselves obey the identities of
`TauCeti/CategoryTheory/Thin.lean` (`CategoryTheory.Functor.map_comp_map_eq`,
`CategoryTheory.Functor.map_eq_id`, `CategoryTheory.Functor.map_map_apply`, ...), which hold for
any functor out of a thin category.

## Main results

* `TopCat.Presheaf.isCompatible_of_forall_exists_map_eq`: a family of sections, any two of which are
  restrictions of a common section, is compatible.
* `TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup`: two sections of a sheaf that agree on the
  intersection of their domains glue to a unique section over the union.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.Presheaf

universe w v u

variable {C : Type u} [Category.{v} C] {T : TopCat.{w}}

/-- A family of sections is compatible as soon as any two of its sections are restrictions of a
common section over an open containing both of their domains. -/
theorem isCompatible_of_forall_exists_map_eq {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {F : Presheaf C T}
    {ι : Type*} {U : ι → Opens T} {sf : ∀ i, ToType (F.obj (op (U i)))}
    (h : ∀ i j, ∃ (W : Opens T) (t : ToType (F.obj (op W))) (hiW : U i ≤ W) (hjW : U j ≤ W),
      F.map (homOfLE hiW).op t = sf i ∧ F.map (homOfLE hjW).op t = sf j) :
    IsCompatible F U sf := by
  intro i j
  obtain ⟨W, t, hiW, hjW, hi, hj⟩ := h i j
  rw [← hi, ← hj]
  exact F.map_map_apply_eq_map_map_apply _ _ _ _ t

/-- Two sections of a sheaf over `U` and `V` that agree on `U ⊓ V` glue to a unique section over
`U ⊔ V`, for a sheaf valued in a concrete category whose forgetful functor preserves pullbacks. -/
theorem IsSheaf.existsUnique_gluing_sup {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [PreservesLimitsOfShape WalkingCospan (forget C)] {F : Presheaf C T} (hF : F.IsSheaf)
    {U V : Opens T} (a : ToType (F.obj (op U))) (b : ToType (F.obj (op V)))
    (h : F.map (homOfLE inf_le_left).op a = F.map (homOfLE inf_le_right).op b) :
    ∃! s : ToType (F.obj (op (U ⊔ V))),
      F.map (homOfLE le_sup_left).op s = a ∧ F.map (homOfLE le_sup_right).op s = b := by
  have hP := (IsPullback.of_isLimit (Sheaf.isLimitPullbackCone ⟨F, hF⟩ U V)).map (forget C)
  obtain ⟨s, hs⟩ := Types.exists_of_isPullback hP a b h
  exact ⟨s, hs, fun s' hs' ↦
    Types.ext_of_isPullback hP (hs'.1.trans hs.1.symm) (hs'.2.trans hs.2.symm)⟩

end TopCat.Presheaf
