/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
public import TauCeti.RingTheory.Flat.Balanced.Basic

import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Restriction

/-!
# Flat modules over a ring and over its one-object category

A left `A`-module `M` corresponds, under `TauCeti.moduleCatEquivModCat A`, to a module over the
one-object preadditive category `SingleObj Aᵐᵒᵖ`, on which `op a` acts as `a • -`. A relation
`∑ j, F(β j)(y j) = 0` in that module is a relation `∑ j, unop (β j) • y j = 0` in `M`, and a
matrix of morphisms annihilating the row `β` is a matrix of ring elements annihilating the row
`unop ∘ β`, because `f ≫ g = op (unop f * unop g)` in `SingleObj Aᵐᵒᵖ`. The equational criterion
`TauCeti.Module.balancedFlat_iff_equational_criterion` therefore identifies flatness of `M`
(`TauCeti.Module.BalancedFlat`) with equational flatness (`TauCeti.ModCat.Flat`) of the
corresponding module, in every module universe (`TauCeti.Module.balancedFlat_iff_flat_singleObj`);
read from the side of the one-object category, this is
`TauCeti.ModCat.balancedFlat_moduleCatEquivModCat_inverse_obj_iff`.
The same holds over the small model of `SingleObj Aᵐᵒᵖ` in a universe `v` in which `A` is small
(`TauCeti.balancedFlat_iff_flat_smallModel`), also for the degree-`n` opcycles of a chain complex
(`TauCeti.balancedFlat_opcycles_iff_smallModel`). Likewise, a right `A`-module is flat exactly when
the corresponding module over the opposite of that small model is
(`TauCeti.balancedFlat_mulOpposite_iff_flat_smallModelOp`).
-/

public section

universe v u

open CategoryTheory Opposite MulOpposite

open scoped SmallModel

namespace TauCeti.Module

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

/-- A left `A`-module is flat if and only if the corresponding module over the one-object category
`SingleObj Aᵐᵒᵖ` is flat in the equational sense. -/
theorem balancedFlat_iff_flat_singleObj :
    BalancedFlat A M ↔ ((moduleCatEquivModCat A).functor.obj (ModuleCat.of A M)).Flat := by
  have hmap {X Y : SingleObj Aᵐᵒᵖ} (f : X ⟶ Y) (y : M) :
      ((moduleCatEquivModCat A).functor.obj (ModuleCat.of A M)).obj.map f.op y = unop f • y := by
    simp only [moduleCatEquivModCat_functor_obj_obj_map, Quiver.Hom.unop_op]
    exact DistribSMul.toAddMonoidHom_apply _ (MulOpposite.unop f) y
  rw [balancedFlat_iff_equational_criterion]
  constructor
  · intro H
    refine ⟨fun X n Y β y hy ↦ ?_⟩
    obtain ⟨m, b, z, hyz, hb⟩ := H (a := fun j ↦ unop (β j)) (x := y)
      ((Finset.sum_congr rfl fun j _ ↦ hmap (β j) (y j)).symm.trans hy)
    refine ModCat.isTrivialRelation_def.mpr ⟨m, fun _ ↦ X, z, fun i j ↦ op (b j i),
      fun j ↦ (hyz j).trans (Finset.sum_congr rfl fun i _ ↦ (hmap (op (b j i)) (z i)).symm),
      fun i ↦ ?_⟩
    simpa [SingleObj.comp_as_mul] using congrArg MulOpposite.op (hb i)
  · intro H n a x hx
    obtain ⟨m, Z, z, α, hy, hα⟩ := ModCat.isTrivialRelation_def.mp
      (H.isTrivialRelation (X := SingleObj.star Aᵐᵒᵖ) (Y := fun _ ↦ SingleObj.star Aᵐᵒᵖ)
        (fun j ↦ op (a j)) x ((Finset.sum_congr rfl fun j _ ↦ hmap (op (a j)) (x j)).trans hx))
    refine ⟨m, fun j i ↦ unop (α i j), z,
      fun j ↦ (hy j).trans (Finset.sum_congr rfl fun i _ ↦ hmap (α i j) (z i)), fun i ↦ ?_⟩
    apply MulOpposite.op_injective
    simpa [SingleObj.comp_as_mul] using hα i

end TauCeti.Module

namespace TauCeti.ModCat

variable {A : Type u} [Ring A]

/-- A module over the one-object category `SingleObj Aᵐᵒᵖ` is flat in the equational sense if and
only if the corresponding left `A`-module is flat. -/
theorem balancedFlat_moduleCatEquivModCat_inverse_obj_iff (F : ModCat.{v} (SingleObj Aᵐᵒᵖ)) :
    Module.BalancedFlat A ((moduleCatEquivModCat A).inverse.obj F) ↔ F.Flat := by
  let E := moduleCatEquivModCat.{v} A
  let i : E.functor.obj (E.inverse.obj F) ≅ F := E.counitIso.app F
  rw [Module.balancedFlat_iff_flat_singleObj]
  exact ⟨fun h ↦ have := h; Flat.of_iso i, fun _ ↦ Flat.of_iso i.symm⟩

end TauCeti.ModCat

namespace TauCeti

variable {A : Type u} [Ring A] [Small.{v} A]

/-- A left module is flat exactly when the corresponding module over the small model of
`SingleObj Aᵐᵒᵖ` is flat. -/
theorem balancedFlat_iff_flat_smallModel (M : ModuleCat.{v} A) :
    Module.BalancedFlat A M ↔ ((moduleCatEquivModCatSmallModel A).functor.obj M).Flat :=
  Module.balancedFlat_iff_flat_singleObj.trans
    ((equivSmallModel.{v} (SingleObj Aᵐᵒᵖ)).symm.flat_restrictModCat_functor_iff _).symm

/-- A right module is flat exactly when the corresponding right module over the small model of
`SingleObj Aᵐᵒᵖ` is flat. -/
theorem balancedFlat_mulOpposite_iff_flat_smallModelOp (N : ModuleCat.{v} Aᵐᵒᵖ) :
    Module.BalancedFlat Aᵐᵒᵖ N ↔
      ((moduleCatMulOppositeEquivModCatSmallModelOp A).functor.obj N).Flat := by
  let m := SingleObj.mulOppositeEquiv Aᵐᵒᵖ
  have : m.symm.functor.Additive := inferInstanceAs m.inverse.Additive
  -- Both sides restrict the module over `SingleObj Aᵐᵒᵖᵐᵒᵖ` along equivalences.
  exact Module.balancedFlat_iff_flat_singleObj.trans
    ((m.symm.flat_restrictModCat_functor_iff _).symm.trans
      ((equivSmallModel.{v} (SingleObj Aᵐᵒᵖ)).symm.op.flat_restrictModCat_functor_iff _).symm)

/-- The degree-`n` opcycles (the cokernel of the incoming differential) of a chain complex of left
modules are flat exactly when the degree-`n` opcycles of the corresponding complex of modules over
the small model of `SingleObj Aᵐᵒᵖ` are flat. -/
theorem balancedFlat_opcycles_iff_smallModel (K : ChainComplex (ModuleCat.{v} A) ℕ) (n : ℕ) :
    Module.BalancedFlat A (K.opcycles n) ↔
      ((((moduleCatEquivModCatSmallModel A).functor.mapHomologicalComplex _).obj K).opcycles
        n).Flat := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  let e : ((E.functor.mapHomologicalComplex _).obj K).opcycles n ≅ E.functor.obj (K.opcycles n) :=
    (K.sc n).mapOpcyclesIso E.functor
  exact (balancedFlat_iff_flat_smallModel _).trans ⟨fun _ ↦ ModCat.Flat.of_iso e.symm,
    fun _ ↦ ModCat.Flat.of_iso e⟩

end TauCeti
