/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CharacterModule
public import TauCeti.Algebra.Module.CharacterModule.MulOpposite
public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
public import TauCeti.RingTheory.Flat.Balanced.Basic

import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Lambek
import TauCeti.RingTheory.Flat.Balanced.SingleObj

/-!
# Lambek's criterion for flat modules over a ring

A left module `M` over a ring `A` is flat (`TauCeti.Module.BalancedFlat A M`) if and only if its
character module `M⁺ = Hom_ℤ(M, ℚ ⧸ ℤ)`, a right `A`-module by `(χ · a) m = χ (a m)`
(`CharacterModule.instModuleMulOpposite`), is injective
(`TauCeti.Module.balancedFlat_iff_injective_characterModule`).

This is deduced from Lambek's criterion for modules over a preadditive category,
`TauCeti.ModCat.flat_iff_injective_dual`, applied to the one-object category `SingleObj Aᵐᵒᵖ`.
Under the equivalences `moduleCatEquivModCat` and `moduleCatMulOppositeEquivModCatOp`, the dual of
the module corresponding to `M` with respect to the rational circle `ℚ ⧸ ℤ`, an injective
cogenerator of abelian groups, is the right module corresponding to `M⁺`
(`ModuleCat.dualSingleObjIso`).

## References

* J. Lambek, *A module is flat if and only if its character module is injective*, Canad. Math. Bull.
  7 (1964), 237–243, Theorem, p. 239.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  (4.9), p. 125.
-/

public section

open CategoryTheory Opposite CharacterModule TauCeti

universe v u

namespace ModuleCat

variable {A : Type u} [Ring A]

/-- At each object of `(SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ`, the value of the dual of the module corresponding to
a left `A`-module `M` with respect to the rational circle `ℚ ⧸ ℤ` is the character module `M⁺`. -/
noncomputable def dualSingleObjAddEquiv (M : ModuleCat.{v} A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ) :
    ((ModCat.dual ℤ (ModuleCat.of ℤ (ULift.{v} (AddCircle (1 : ℚ))))).obj
        (op ((moduleCatEquivModCat A).functor.obj M))).obj.obj X ≃+ CharacterModule M :=
  (ModCat.dualValueIso ℤ _ _ X).addCommGroupIsoToAddEquiv.trans (homULiftAddCircleAddEquiv _)

/-- The character attached to an element `g` of the dual sends `m` to the value at `m` of the
linear map corresponding to `g`. -/
theorem dualSingleObjAddEquiv_apply (M : ModuleCat.{v} A) (X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ)
    (g : ((ModCat.dual ℤ (ModuleCat.of ℤ (ULift.{v} (AddCircle (1 : ℚ))))).obj
      (op ((moduleCatEquivModCat A).functor.obj M))).obj.obj X) (m : M) :
    dualSingleObjAddEquiv M X g m = ((ModCat.dualValueIso ℤ _ _ X).hom g m).down :=
  homULiftAddCircleAddEquiv_apply _ ((ModCat.dualValueIso ℤ _ _ X).hom g) m

/-- Over the one-object category `SingleObj Aᵐᵒᵖ`, the dual of the module corresponding to a left
`A`-module `M` with respect to the rational circle `ℚ ⧸ ℤ` is the right module corresponding to the
character module `M⁺`. -/
noncomputable def dualSingleObjIso (M : ModuleCat.{v} A) :
    (ModCat.dual ℤ (ModuleCat.of ℤ (ULift.{v} (AddCircle (1 : ℚ))))).obj
        (op ((moduleCatEquivModCat A).functor.obj M)) ≅
      (moduleCatMulOppositeEquivModCatOp A).functor.obj (ModuleCat.of Aᵐᵒᵖ (CharacterModule M)) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun X ↦ (dualSingleObjAddEquiv M X).toAddCommGrpIso)
    fun f ↦ by
      ext g
      refine CharacterModule.ext (A := M) fun m ↦ ?_
      -- The morphism `f` is a scalar `a : Aᵐᵒᵖ`, acting on `M⁺` by `(χ · a) m = χ (a m)`.
      rw [moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map]
      change dualSingleObjAddEquiv M _ (((ModCat.dual ℤ _).obj (op _)).obj.map f g) m =
        ((show Aᵐᵒᵖ from f.unop.unop) • dualSingleObjAddEquiv M _ g) m
      rw [mulOpposite_smul_apply, dualSingleObjAddEquiv_apply, dualSingleObjAddEquiv_apply,
        ModCat.dual_obj_map_apply]
      -- The lifted value at `X` is `M` itself only up to unfolding `liftToModuleCat`, hence `erw`.
      erw [ConcreteCategory.comp_apply, AdditiveFunctor.liftToModuleCat_map_apply,
        moduleCatEquivModCat_functor_obj_obj_map]
      rfl)

end ModuleCat

namespace TauCeti.Module

variable {A : Type u} [Ring A] (M : Type u) [AddCommGroup M] [Module A M]

/-- **Lambek's criterion.** A left module over a ring is flat if and only if its character module
`Hom_ℤ(M, ℚ ⧸ ℤ)` is an injective right module. -/
theorem balancedFlat_iff_injective_characterModule :
    BalancedFlat A M ↔ Module.Injective Aᵐᵒᵖ (CharacterModule M) := by
  rw [balancedFlat_iff_flat_singleObj, ModCat.flat_iff_injective_dual ℤ _
    ModuleCat.isCoseparator_uliftAddCircle, Module.injective_iff_injective_object,
    ← (moduleCatMulOppositeEquivModCatOp A).map_injective_iff]
  exact ⟨fun _ ↦ Injective.of_iso (ModuleCat.dualSingleObjIso (.of A M)) inferInstance,
    fun _ ↦ Injective.of_iso (ModuleCat.dualSingleObjIso (.of A M)).symm inferInstance⟩

end TauCeti.Module
