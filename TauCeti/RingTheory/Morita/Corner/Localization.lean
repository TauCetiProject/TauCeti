/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import TauCeti.RingTheory.Morita.Corner.Exact

/-!
# Serre localization at an idempotent

For any idempotent `e` in a ring `A`, the functor `M ↦ eM` exhibits the category of left
`eAe`-modules as the Serre quotient of left `A`-modules by the modules annihilated by `e`.
This lets one isolate the part of a module category seen by a chosen set of idempotents.

The action map `IsIdempotentElem.smulTopActionHom` and evaluation at `e` from
`IsIdempotentElem.cornerCounitIso` give the unit and counit of the adjunction with
coinduction. The counit is invertible for every idempotent, so coinduction is fully faithful.
Exactness of the corner functor then gives the localization by Mathlib's
`CategoryTheory.Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint`.
-/

public section

open CategoryTheory
open scoped Pointwise

universe v u

namespace IsIdempotentElem

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- The natural action map from a module to the coinduction of its corner. -/
def cornerUnit : 𝟭 (ModuleCat.{max u v} A) ⟶ he.cornerFunctor ⋙ he.cornerCoindFunctor where
  app M := ModuleCat.ofHom (he.smulTopActionHom M)
  naturality {M N} f := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun m ↦ LinearMap.ext fun x ↦ Subtype.ext ?_
    refine (he.coe_smulTopActionHom_apply_apply N (f.hom m) x).trans ?_
    symm
    have h := he.cornerCoindFunctor_map_hom_apply (he.cornerFunctor.map f)
      (he.smulTopActionHom M m)
    refine (congrArg Subtype.val (LinearMap.congr_fun h x)).trans ?_
    exact (he.coe_cornerFunctor_map_hom_apply f (he.smulTopActionHom M m x)).trans
      (by rw [he.coe_smulTopActionHom_apply_apply, map_smul])

@[simp]
theorem cornerUnit_app_hom (M : ModuleCat.{max u v} A) :
    (he.cornerUnit.app M).hom = he.smulTopActionHom M := (rfl)

/-- Taking the corner `eM` is left adjoint to coinduction `N ↦ Hom_{eAe}(eA, N)`. -/
def cornerCoindAdjunction : he.cornerFunctor ⊣ he.cornerCoindFunctor.{v} where
  unit := he.cornerUnit
  counit := he.cornerCounitIso.hom
  left_triangle_components M := by
    -- Evaluating the action map at e sends m ∈ eM to e • m = m.
    refine ModuleCat.hom_ext <| LinearMap.ext fun m ↦ ?_
    refine (he.cornerCounitIso_hom_app_hom_apply (he.cornerFunctor.obj M)
      ((he.cornerFunctor.map (he.cornerUnit.app M)).hom m)).trans ?_
    have h := he.coe_cornerFunctor_map_hom_apply (he.cornerUnit.app M) m
    refine Subtype.ext <| (congrArg Subtype.val (LinearMap.congr_fun h he.smulTopGen)).trans ?_
    rw [he.cornerUnit_app_hom, ModuleCat.hom_id, LinearMap.id_apply]
    exact (he.coe_smulTopActionHom_apply_apply M m.val he.smulTopGen).trans <| by
      rw [he.coe_smulTopGen, he.smul_eq_self_of_mem_smul_top m.property]
  right_triangle_components N := by
    -- At x ∈ eA the composite sends f to (x • f)(e) = f(e * x) = f(x).
    refine ModuleCat.hom_ext <| LinearMap.ext
      fun f : ↥(e • (⊤ : Submodule ℤ A)) →ₗ[he.Corner] N ↦ LinearMap.ext fun x ↦ ?_
    have h := he.cornerCoindFunctor_map_hom_apply (he.cornerCounitIso.hom.app N)
      ((he.cornerUnit.app (he.cornerCoindFunctor.obj N)).hom f)
    rw [he.cornerUnit_app_hom] at h
    refine (LinearMap.congr_fun h x).trans ?_
    refine (he.cornerCounitIso_hom_app_hom_apply N (he.smulTopActionHom _ f x)).trans ?_
    refine (LinearMap.congr_fun (he.coe_smulTopActionHom_apply_apply _ f x) he.smulTopGen).trans ?_
    refine (he.smul_smulTop_linearMap_apply x.val f he.smulTopGen).trans ?_
    exact congrArg f (Subtype.ext <| by
      rw [he.coe_smulTopMulRight_apply, he.coe_smulTopGen, ← smul_eq_mul,
        he.smul_eq_self_of_mem_smul_top x.property])

/-- The unit sends `m` to the action map `x ↦ x • m` on `eA`. -/
@[simp]
theorem cornerCoindAdjunction_unit :
    he.cornerCoindAdjunction.{v}.unit = he.cornerUnit := (rfl)

/-- The counit is evaluation at `e`. -/
@[simp]
theorem cornerCoindAdjunction_counit :
    he.cornerCoindAdjunction.{v}.counit = he.cornerCounitIso.hom := (rfl)

instance : he.cornerFunctor.{max u v}.IsLeftAdjoint :=
  he.cornerCoindAdjunction.isLeftAdjoint

instance : he.cornerCoindFunctor.{v}.IsRightAdjoint :=
  he.cornerCoindAdjunction.isRightAdjoint

/-- Coinduction embeds the corner module category fully faithfully into `A`-modules. -/
noncomputable def fullyFaithfulCornerCoindFunctor : he.cornerCoindFunctor.{v}.FullyFaithful := by
  have : IsIso he.cornerCoindAdjunction.{v}.counit := by
    rw [cornerCoindAdjunction_counit]
    infer_instance
  exact he.cornerCoindAdjunction.fullyFaithfulROfIsIsoCounit

instance : he.cornerCoindFunctor.{v}.Full :=
  he.fullyFaithfulCornerCoindFunctor.full

instance : he.cornerCoindFunctor.{v}.Faithful :=
  he.fullyFaithfulCornerCoindFunctor.faithful

/-- The kernel of the corner functor consists of the modules annihilated by `e`. -/
-- Rewrite the kernel before `ObjectProperty.prop_inverseImage_iff` unfolds it.
@[simp high]
theorem kernel_cornerFunctor_iff (M : ModuleCat.{v} A) :
    he.cornerFunctor.kernel M ↔ ∀ m : M, e • m = 0 := by
  rw [Functor.kernel, ObjectProperty.prop_inverseImage_iff, cornerFunctor_obj,
    ModuleCat.isZero_of_iff_subsingleton, Submodule.subsingleton_iff_eq_bot]
  simp [Submodule.eq_bot_iff]

/-- Taking the corner realizes the Serre quotient by the modules annihilated by `e`. -/
instance isLocalization_cornerFunctor :
    he.cornerFunctor.{max u v}.IsLocalization he.cornerFunctor.kernel.isoModSerre :=
  Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint he.cornerCoindAdjunction

end IsIdempotentElem
