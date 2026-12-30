/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import TauCeti.RingTheory.Almost.BasicSetup
import TauCeti.Algebra.Category.ModuleCat.End

/-!
# Limits and colimits of almost zero modules

For a basic setup `S` over a commutative ring `V` and any category `J`, the following instances
give closure of the almost zero modules in `ModuleCat V` under diagrams of shape `J`.

* `TauCeti.Almost.BasicSetup.almostZero_isClosedUnderLimitsOfShape` gives closure under limits,
  including products for discrete shapes.
* `TauCeti.Almost.BasicSetup.almostZero_isClosedUnderColimitsOfShape` gives closure under colimits,
  including coproducts for discrete shapes.
-/

public section

universe u v

open CategoryTheory

namespace TauCeti.Almost.BasicSetup

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- A limit of almost zero modules is almost zero for any diagram shape. -/
instance almostZero_isClosedUnderLimitsOfShape (J : Type*) [Category* J] :
    (S.almostZero : ObjectProperty (ModuleCat.{v} V)).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro M ⟨h⟩
    rw [S.almostZero_iff]
    refine S.isAlmostZero_iff_le_annihilator.mpr fun r hr ↦
      ModuleCat.smul_id_eq_zero_iff_mem_annihilator.mp (h.isLimit.hom_ext fun j ↦ ?_)
    have hj : r • 𝟙 (h.diag.obj j) = 0 :=
      ModuleCat.smul_id_eq_zero_iff_mem_annihilator.mpr
        (S.isAlmostZero_iff_le_annihilator.mp ((S.almostZero_iff _).mp (h.prop_diag_obj j)) hr)
    rw [Linear.smul_comp, Category.id_comp, Limits.zero_comp]
    rw [← Category.comp_id (h.π.app j), ← Linear.comp_smul, hj, Limits.comp_zero]

/-- A colimit of almost zero modules is almost zero for any diagram shape. -/
instance almostZero_isClosedUnderColimitsOfShape (J : Type*) [Category* J] :
    (S.almostZero : ObjectProperty (ModuleCat.{v} V)).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨h⟩
    rw [S.almostZero_iff]
    refine S.isAlmostZero_iff_le_annihilator.mpr fun r hr ↦
      ModuleCat.smul_id_eq_zero_iff_mem_annihilator.mp (h.isColimit.hom_ext fun j ↦ ?_)
    have hj : r • 𝟙 (h.diag.obj j) = 0 :=
      ModuleCat.smul_id_eq_zero_iff_mem_annihilator.mpr
        (S.isAlmostZero_iff_le_annihilator.mp ((S.almostZero_iff _).mp (h.prop_diag_obj j)) hr)
    rw [Linear.comp_smul, Category.comp_id, Limits.comp_zero]
    rw [← Category.id_comp (h.ι.app j), ← Linear.smul_comp, hj, Limits.zero_comp]

end TauCeti.Almost.BasicSetup
